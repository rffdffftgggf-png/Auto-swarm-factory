#!/usr/bin/env python3
"""swarm_engine.py - API-free, perpetual, self-evolving software factory (Python stdlib only)."""
from __future__ import annotations

import array
import asyncio
import colorsys
import concurrent.futures as cf
import html as htmllib
import json
import math
import os
import random
import re
import shutil
import signal
import subprocess
import tempfile
import textwrap
import time
import timeit
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parent
STATE = ROOT / "state.json"
DOCS = ROOT / "docs"
TOOLS = DOCS / "tools"
MODS = ROOT / "modules"

TICK = 10.0
GROWTH = 1.50
START = 10
CEILING = 100_0000
RUNTIME = int(os.environ.get("RUNTIME_SECONDS", "18000"))
CHECKPOINT_EVERY = 60
DISK_SOFT = 150 * 1024 * 1024
DISK_HARD = 200 * 1024 * 1024
MASK = (1 << 64) - 1
NODE = shutil.which("node")

NICHES = ("classic", "minimal", "wide", "mono", "compact", "roomy", "serif", "bold")
FONTS = ("system-ui,Segoe UI,Roboto,sans-serif", "Georgia,serif",
         "ui-monospace,Menlo,Consolas,monospace", "Verdana,Geneva,sans-serif")


def log(msg: str) -> None:
    print(time.strftime("%H:%M:%S ") + msg, flush=True)


# --------------------------------------------------------------------------- genetics
def bits(seed: int, lo: int, n: int) -> int:
    return (seed >> lo) & ((1 << n) - 1)


def mutate(seed: int, r: random.Random) -> int:
    for _ in range(r.randint(1, 3)):
        seed ^= 1 << r.randrange(64)
    return seed & MASK


def cross(a: int, b: int, r: random.Random) -> int:
    m = r.getrandbits(64)
    c = (a & m) | (b & ~m & MASK)
    return ((c & ~7) | (a & 7)) & MASK


def F(t: str, **kw) -> str:
    for k, v in kw.items():
        t = t.replace("@@%s@@" % k, str(v))
    return t


def hsl_hex(h: float, s: float, l: float) -> str:
    r, g, b = colorsys.hls_to_rgb(h % 1.0, min(max(l, 0), 1), min(max(s, 0), 1))
    return "#%02x%02x%02x" % (round(r * 255), round(g * 255), round(b * 255))


def rel_lum(h: str) -> float:
    def ch(v: float) -> float:
        v /= 255
        return v / 12.92 if v <= 0.03928 else ((v + 0.055) / 1.055) ** 2.4
    r, g, b = (int(h[i:i + 2], 16) for i in (1, 3, 5))
    return 0.2126 * ch(r) + 0.7152 * ch(g) + 0.0722 * ch(b)


def wcag(a: str, b: str) -> float:
    la, lb = rel_lum(a), rel_lum(b)
    return (max(la, lb) + 0.05) / (min(la, lb) + 0.05)


def decode(seed: int) -> dict:
    return dict(
        seed=seed, si=bits(seed, 0, 3) % len(SPECIES_NAMES), mask=bits(seed, 3, 12),
        dec=(2, 3, 4, 5, 6, 8, 10, 12)[bits(seed, 15, 3)],
        radius=(0, 2, 4, 6, 8, 10, 12, 16)[bits(seed, 18, 3)],
        hue=bits(seed, 21, 8) / 256.0, bgl=bits(seed, 29, 4) / 15.0, fgl=bits(seed, 33, 4) / 15.0,
        sat=(bits(seed, 37, 3) + 1) / 8.0, hue2=bits(seed, 40, 8) / 256.0,
        font=bits(seed, 48, 2), niche=bits(seed, 50, 3),
        indent=(2, 4, 3, 8, 1, 6, 2, 4)[bits(seed, 53, 3)],
    )


def palette(p: dict):
    bg = hsl_hex(p["hue"], p["sat"] * 0.5, p["bgl"])
    fg = hsl_hex(p["hue"], p["sat"] * 0.4, p["fgl"])
    ac = hsl_hex(p["hue2"], p["sat"], 0.5)
    on = "#000000" if wcag(ac, "#000000") >= wcag(ac, "#ffffff") else "#ffffff"
    return bg, fg, ac, on


# --------------------------------------------------------------------------- templates
def feat(name, py="", test="", bench="", html="", js=""):
    return dict(name=name, py=py, test=test, bench=bench, html=html, js=js)


PRELUDE = r"""function $(i){return document.getElementById(i);}
function addBtn(label,fn){var b=document.createElement('button');b.type='button';b.textContent=label;b.onclick=fn;$('btns').appendChild(b);}
"""

CSS = r"""
:root{--bg:@@bg@@;--fg:@@fg@@;--ac:@@ac@@;--on:@@on@@;--r:@@r@@px}
*{box-sizing:border-box}
body{margin:0;padding:1.25rem;background:var(--bg);color:var(--fg);font:16px/1.55 @@font@@}
main{max-width:720px;margin:0 auto}
h1{font-size:1.6rem;margin:.2rem 0}
.d{margin:.2rem 0 1rem}
label{display:block;margin:.5rem 0}
input,select,textarea{font:inherit;color:var(--fg);background:var(--bg);border:2px solid var(--fg);border-radius:var(--r);padding:.5rem .7rem;margin:.25rem .25rem .25rem 0;max-width:100%}
textarea{width:100%;min-height:8rem;font-family:ui-monospace,Menlo,Consolas,monospace}
button{font:inherit;font-weight:600;color:var(--on);background:var(--ac);border:2px solid var(--ac);border-radius:var(--r);padding:.5rem 1rem;margin:.25rem .25rem .25rem 0;cursor:pointer}
button:focus-visible,input:focus-visible,select:focus-visible,textarea:focus-visible,a:focus-visible{outline:3px solid var(--ac);outline-offset:2px}
a{color:var(--fg)}
.row{display:flex;flex-wrap:wrap;align-items:center}
.big{font-size:1.4rem;font-weight:700}
.err{font-weight:700;min-height:1.2em}
.sw{margin:.3rem 0}
.chip{display:inline-block;width:1.2em;height:1.2em;border:1px solid var(--fg);border-radius:var(--r);vertical-align:middle;margin-right:.5em}
"""

NICHE_CSS = (
    "main{border:2px solid var(--fg);border-radius:var(--r);padding:1.25rem}",
    "main{max-width:560px}",
    "main{max-width:980px}textarea{min-height:14rem}",
    "body{font-family:ui-monospace,Menlo,Consolas,monospace}h1{text-transform:uppercase;letter-spacing:.05em}",
    "body{padding:.5rem;font-size:15px}textarea{min-height:5rem}",
    "main{padding:2rem 1rem;line-height:1.85}",
    "body{font-family:Georgia,'Times New Roman',serif}",
    "h1{font-size:2.3rem}button{text-transform:uppercase;letter-spacing:.04em}",
)


def shell(p: dict, title: str, desc: str, body: str, js: str) -> str:
    bg, fg, ac, on = palette(p)
    css = F(CSS, bg=bg, fg=fg, ac=ac, on=on, r=p["radius"], font=FONTS[p["font"]]) + NICHE_CSS[p["niche"]]
    t = htmllib.escape(title)
    return (
        "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n"
        "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">\n"
        "<meta name=\"description\" content=\"" + htmllib.escape(desc) + "\">\n"
        "<title>" + t + "</title>\n<style>" + css + "</style>\n</head>\n<body>\n<main>\n"
        "<h1>" + t + "</h1>\n<p class=\"d\">" + htmllib.escape(desc) + "</p>\n" + body +
        "\n<p><a href=\"../index.html\">All tools</a></p>\n</main>\n<script>\n(function(){\n"
        + PRELUDE + js + "\n})();\n</script>\n</body>\n</html>\n"
    )


# --------------------------------------------------------------------------- species: unit converter
UNIT_DATA = {
    "length": {"m": 1.0, "km": 1000.0, "cm": 0.01, "mm": 0.001, "mi": 1609.344, "yd": 0.9144, "ft": 0.3048, "in": 0.0254},
    "mass": {"kg": 1.0, "g": 0.001, "mg": 1e-06, "lb": 0.45359237, "oz": 0.028349523125, "t": 1000.0},
    "volume": {"l": 1.0, "ml": 0.001, "gal": 3.785411784, "qt": 0.946352946, "cup": 0.2365882365, "floz": 0.0295735295625},
    "speed": {"mps": 1.0, "kmh": 1 / 3.6, "mph": 0.44704, "kn": 1852 / 3600},
    "data": {"B": 1, "KB": 1024, "MB": 1024 ** 2, "GB": 1024 ** 3, "TB": 1024 ** 4},
    "temperature": {"C": None, "F": None, "K": None},
    "area": {"m2": 1.0, "km2": 1e6, "cm2": 1e-4, "ha": 1e4, "acre": 4046.8564224, "ft2": 0.09290304},
    "time": {"s": 1.0, "min": 60.0, "h": 3600.0, "d": 86400.0, "wk": 604800.0},
}

UNIT_PY = r"""
DEC = @@dec@@
CATS = {}


def convert(cat, value, src, dst):
    if cat == 'temperature':
        k = (value + 273.15) if src == 'C' else (((value - 32) * 5 / 9 + 273.15) if src == 'F' else value)
        return (k - 273.15) if dst == 'C' else (((k - 273.15) * 9 / 5 + 32) if dst == 'F' else k)
    table = CATS[cat]
    return value * table[src] / table[dst]


def fmt(value):
    return round(value, DEC)
"""

UNIT_JS = r"""
var CATS={},HOOKS=[],DEC=@@dec@@;
var cat=$('cat'),val=$('val'),fromS=$('from'),toS=$('to'),out=$('out');
function conv(c,v,s,d){
 if(c==='temperature'){var k=s==='C'?v+273.15:(s==='F'?(v-32)*5/9+273.15:v);return d==='C'?k-273.15:(d==='F'?(k-273.15)*9/5+32:k);}
 return v*CATS[c][s]/CATS[c][d];
}
function fillUnits(){
 var u=Object.keys(CATS[cat.value]);
 [fromS,toS].forEach(function(s,k){s.textContent='';u.forEach(function(x){var o=document.createElement('option');o.value=x;o.textContent=x;s.appendChild(o);});s.selectedIndex=Math.min(k,u.length-1);});
}
function run(){
 var v=parseFloat(val.value);
 out.textContent=isNaN(v)?'':String(+conv(cat.value,v,fromS.value,toS.value).toFixed(DEC));
 HOOKS.forEach(function(h){h(v);});
}
"""

UNIT_TAIL = r"""
Object.keys(CATS).forEach(function(c){var o=document.createElement('option');o.value=c;o.textContent=c;cat.appendChild(o);});
cat.onchange=function(){fillUnits();run();};
[val,fromS,toS].forEach(function(e){e.oninput=run;e.onchange=run;});
fillUnits();run();
"""


def sp_unit(p):
    feats = []
    for n, d in UNIT_DATA.items():
        u = list(d)
        t = ("for _a in CATS[%r]:\n    for _b in CATS[%r]:\n"
             "        assert abs(convert(%r, convert(%r, 3.5, _a, _b), _b, _a) - 3.5) < 1e-9") % (n, n, n, n)
        if n == "temperature":
            t += "\nassert abs(convert('temperature', 100, 'C', 'F') - 212) < 1e-9"
        feats.append(feat(n, py="CATS[%r] = %r" % (n, d), test=t,
                          bench="convert(%r, 12.5, %r, %r)" % (n, u[0], u[1]),
                          js="CATS[%s]=%s;" % (json.dumps(n), json.dumps(d))))
    feats.append(feat("swap", js="addBtn('Swap units',function(){var t=fromS.value;fromS.value=toS.value;toS.value=t;run();});"))
    feats.append(feat("table", html='<div id="tbl"></div>', js=r"""
HOOKS.push(function(v){var t=$('tbl');t.textContent='';if(isNaN(v))return;Object.keys(CATS[cat.value]).forEach(function(u){var d=document.createElement('div');d.textContent=u+': '+(+conv(cat.value,v,fromS.value,u).toFixed(DEC));t.appendChild(d);});});
"""))
    return dict(
        title="Unit Converter", desc="Convert between common units instantly in your browser.",
        py=F(UNIT_PY, dec=p["dec"]), test="assert CATS\nassert fmt(1.23456789012) == round(1.23456789012, DEC)", bench="",
        html=('<label>Category <select id="cat"></select></label>\n'
              '<div class="row"><input id="val" type="number" step="any" value="1" aria-label="Value">'
              '<select id="from" aria-label="From unit"></select><select id="to" aria-label="To unit"></select></div>\n'
              '<div class="row" id="btns"></div>\n<p class="big">Result: <output id="out"></output></p>'),
        js=F(UNIT_JS, dec=p["dec"]), tail=UNIT_TAIL, feats=feats)


# --------------------------------------------------------------------------- species: calculator
CALC_PY = r"""
import ast
import math
import operator

DEC = @@dec@@
_BIN = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul, ast.Div: operator.truediv}
_UN = {ast.USub: operator.neg, ast.UAdd: operator.pos}
_FUN = {}
_CONST = {}


def _pow(a, b):
    if abs(b) > 1000:
        raise ValueError('exponent too large')
    return a ** b


def _ev(n):
    if isinstance(n, ast.Expression):
        return _ev(n.body)
    if isinstance(n, ast.Constant) and type(n.value) in (int, float):
        return n.value
    if isinstance(n, ast.Name) and n.id in _CONST:
        return _CONST[n.id]
    if isinstance(n, ast.BinOp) and type(n.op) in _BIN:
        return _BIN[type(n.op)](_ev(n.left), _ev(n.right))
    if isinstance(n, ast.UnaryOp) and type(n.op) in _UN:
        return _UN[type(n.op)](_ev(n.operand))
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in _FUN and not n.keywords:
        return _FUN[n.func.id](*[_ev(a) for a in n.args])
    raise ValueError('unsupported expression')


def evaluate(expr):
    value = _ev(ast.parse(expr.strip(), mode='eval'))
    return round(value, DEC) if isinstance(value, float) else value
"""

CALC_TEST = r"""
assert evaluate('2+3*4') == 14
assert evaluate('(1+2)*3') == 9
assert evaluate('10/4') == 2.5
assert evaluate('-3+5') == 2
try:
    evaluate('__import__("os")')
    raise AssertionError('unsafe call accepted')
except ValueError:
    pass
"""

CALC_JS = r"""
var BIN={'+':[1,function(a,b){return a+b;}],'-':[1,function(a,b){return a-b;}],'*':[2,function(a,b){return a*b;}],'/':[2,function(a,b){if(b===0)throw new Error('division by zero');return a/b;}]};
var FUN=Object.create(null),CONST=Object.create(null),HOOKS=[],DEC=@@dec@@;
var exprIn=$('expr'),out=$('out'),err=$('err');
function tokenize(s){
 var out=[],re=/\s*(?:(\d+\.?\d*|\.\d+)|([A-Za-z_]\w*)|(\*\*|\/\/|[-+*\/%^(),]))/y,m;
 s=s.replace(/\s+$/,'');re.lastIndex=0;
 while(re.lastIndex<s.length){
  m=re.exec(s);if(!m)throw new Error('unexpected character');
  if(m[1]!==undefined)out.push({t:'n',v:parseFloat(m[1])});else if(m[2]!==undefined)out.push({t:'i',v:m[2]});else out.push({t:'o',v:m[3]});
 }
 return out;
}
function parse(tk){
 var i=0;
 function peek(){return tk[i];}
 function expect(v){var t=tk[i++];if(!t||t.v!==v)throw new Error('expected '+v);}
 function expr(minp){
  var l=unary();
  for(;;){
   var t=peek();
   if(!t||t.t!=='o'||!BIN[t.v]||BIN[t.v][0]<minp)break;
   var op=BIN[t.v];i++;
   var r=expr(op[2]?op[0]:op[0]+1);
   l=op[1](l,r);
  }
  return l;
 }
 function unary(){
  var t=peek();
  if(t&&t.t==='o'&&(t.v==='-'||t.v==='+')){i++;var v=expr(3);return t.v==='-'?-v:v;}
  return atom();
 }
 function atom(){
  var t=tk[i++];
  if(!t)throw new Error('unexpected end');
  if(t.t==='n')return t.v;
  if(t.t==='o'&&t.v==='('){var v=expr(1);expect(')');return v;}
  if(t.t==='i'){
   if(CONST[t.v]!==undefined)return CONST[t.v];
   if(FUN[t.v]){
    expect('(');var a=[];
    if(!(peek()&&peek().v===')')){a.push(expr(1));while(peek()&&peek().v===','){i++;a.push(expr(1));}}
    expect(')');return FUN[t.v].apply(null,a);
   }
  }
  throw new Error('unexpected token');
 }
 var r=expr(1);
 if(i<tk.length)throw new Error('unexpected trailing input');
 return r;
}
function calc(){
 err.textContent='';
 try{var r=+parse(tokenize(exprIn.value)).toFixed(DEC);out.textContent=String(r);HOOKS.forEach(function(h){h(exprIn.value,r);});}
 catch(e){out.textContent='';err.textContent=String(e.message||e);}
}
$('go').onclick=calc;
exprIn.onkeydown=function(e){if(e.key==='Enter')calc();};
"""


def sp_calc(p):
    feats = [
        feat("pow", py="_BIN[ast.Pow] = _pow", test="assert evaluate('2**10') == 1024\nassert evaluate('-2**2') == -4",
             bench="evaluate('2**8+3')", js="BIN['**']=BIN['^']=[3,function(a,b){return Math.pow(a,b);},1];"),
        feat("mod", py="_BIN[ast.Mod] = operator.mod\n_BIN[ast.FloorDiv] = operator.floordiv",
             test="assert evaluate('17%5') == 2\nassert evaluate('17//5') == 3",
             js="BIN['%']=[2,function(a,b){return a-b*Math.floor(a/b);}];BIN['//']=[2,function(a,b){return Math.floor(a/b);}];"),
        feat("sqrt", py="_FUN['sqrt'] = math.sqrt\n_FUN['abs'] = abs", test="assert evaluate('sqrt(16)') == 4\nassert evaluate('abs(-3)') == 3",
             bench="evaluate('sqrt(144)+abs(-2)')", js="FUN['sqrt']=Math.sqrt;FUN['abs']=Math.abs;"),
        feat("trig", py="_FUN['sin'] = math.sin\n_FUN['cos'] = math.cos\n_FUN['tan'] = math.tan",
             test="assert evaluate('sin(0)') == 0\nassert evaluate('cos(0)') == 1", bench="evaluate('sin(1)*cos(1)')",
             js="FUN['sin']=Math.sin;FUN['cos']=Math.cos;FUN['tan']=Math.tan;"),
        feat("log", py="_FUN['ln'] = math.log\n_FUN['log10'] = math.log10", test="assert evaluate('log10(1000)') == 3\nassert evaluate('ln(1)') == 0",
             js="FUN['ln']=Math.log;FUN['log10']=Math.log10;"),
        feat("const", py="_CONST.update(pi=math.pi, e=math.e)",
             test="assert abs(evaluate('pi') - 3.14159) < 0.01\nassert abs(evaluate('2*pi') - 6.28318) < 0.02",
             js="CONST['pi']=Math.PI;CONST['e']=Math.E;"),
        feat("minmax", py="_FUN['min'] = min\n_FUN['max'] = max", test="assert evaluate('max(1,5,3)') == 5\nassert evaluate('min(4,2,9)') == 2",
             js="FUN['min']=Math.min;FUN['max']=Math.max;"),
        feat("history", html='<ol id="hist"></ol>',
             js="HOOKS.push(function(e,r){var li=document.createElement('li');li.textContent=e+' = '+r;var h=$('hist');h.insertBefore(li,h.firstChild);while(h.children.length>10)h.removeChild(h.lastChild);});"),
    ]
    return dict(
        title="Calculator", desc="A safe expression calculator that runs entirely in your browser.",
        py=F(CALC_PY, dec=p["dec"]), test=CALC_TEST, bench="evaluate('2+3*4-(5/2)')",
        html=('<div class="row"><input id="expr" type="text" autocomplete="off" placeholder="2+3*4" aria-label="Expression">'
              '<button id="go" type="button">Calculate</button></div>\n'
              '<p class="big">= <output id="out"></output></p>\n<div id="err" class="err" role="alert"></div>'),
        js=F(CALC_JS, dec=p["dec"]), tail="", feats=feats)


# --------------------------------------------------------------------------- species: json formatter
JSON_PY = r"""
import json

INDENT = @@indent@@


def format_json(text, indent=INDENT, sort_keys=False):
    return json.dumps(json.loads(text), indent=indent, sort_keys=sort_keys, ensure_ascii=False)
"""

JSON_JS = r"""
var IND=@@indent@@,SORT=false;
var inp=$('in'),out=$('out'),err=$('err');
function act(fn){err.textContent='';try{out.value=fn(inp.value);}catch(e){out.value='';err.textContent=String(e.message||e);}}
function sortKeys(v){
 if(Array.isArray(v))return v.map(sortKeys);
 if(v&&typeof v==='object'){var o={};Object.keys(v).sort().forEach(function(k){o[k]=sortKeys(v[k]);});return o;}
 return v;
}
function parseCSV(t){
 var rows=[],row=[],f='',q=false,i,c;
 for(i=0;i<t.length;i++){
  c=t[i];
  if(q){if(c==='"'){if(t[i+1]==='"'){f+='"';i++;}else q=false;}else f+=c;}
  else if(c==='"')q=true;
  else if(c===','){row.push(f);f='';}
  else if(c==='\n'||c==='\r'){if(c==='\r'&&t[i+1]==='\n')i++;row.push(f);rows.push(row);row=[];f='';}
  else f+=c;
 }
 if(f!==''||row.length){row.push(f);rows.push(row);}
 return rows;
}
function depth(v){
 if(v&&typeof v==='object'){var xs=Array.isArray(v)?v:Object.keys(v).map(function(k){return v[k];});return 1+Math.max.apply(null,[0].concat(xs.map(depth)));}
 return 0;
}
addBtn('Format',function(){act(function(t){var v=JSON.parse(t);return JSON.stringify(SORT?sortKeys(v):v,null,IND);});});
"""


def sp_json(p):
    feats = [
        feat("minify", py="def minify(text):\n    return json.dumps(json.loads(text), separators=(',', ':'), ensure_ascii=False)",
             test="assert minify('{ \"a\" : [ 1 , 2 ] }') == '{\"a\":[1,2]}'", bench="minify('{\"a\": [1, 2, 3]}')",
             js="addBtn('Minify',function(){act(function(t){return JSON.stringify(JSON.parse(t));});});"),
        feat("sort", test="assert format_json('{\"b\":1,\"a\":2}', 2, True).index('\"a\"') < format_json('{\"b\":1,\"a\":2}', 2, True).index('\"b\"')",
             js="addBtn('Sort keys: off',function(){SORT=!SORT;this.textContent='Sort keys: '+(SORT?'on':'off');});"),
        feat("validate", py="def validate(text):\n    try:\n        json.loads(text)\n        return True\n    except ValueError:\n        return False",
             test="assert validate('{}') and not validate('{')", bench="validate('[1,2,3]')",
             js="addBtn('Validate',function(){act(function(t){try{JSON.parse(t);return 'Valid JSON';}catch(e){return 'Invalid: '+e.message;}});});"),
        feat("escape", py="def escape(text):\n    return json.dumps(text)", test=r"assert json.loads(escape('a\"b\nc')) == 'a\"b\nc'",
             js="addBtn('Escape string',function(){act(function(t){return JSON.stringify(t);});});"),
        feat("csv2json", py=r"""import csv
import io


def csv_to_json(text):
    rows = list(csv.DictReader(io.StringIO(text)))
    return json.dumps(rows, indent=INDENT, ensure_ascii=False)""",
             test=r"assert json.loads(csv_to_json('a,b\n1,2\n')) == [{'a': '1', 'b': '2'}]", bench=r"csv_to_json('a,b\n1,2\n3,4\n')",
             js=r"""addBtn('CSV to JSON',function(){act(function(t){var r=parseCSV(t),h=r.shift()||[];return JSON.stringify(r.map(function(x){var o={};h.forEach(function(k,j){o[k]=x[j]===undefined?'':x[j];});return o;}),null,IND);});});"""),
        feat("json2csv", py=r"""import csv
import io


def json_to_csv(text):
    data = json.loads(text)
    cols = []
    for row in data:
        for k in row:
            if k not in cols:
                cols.append(k)
    buf = io.StringIO()
    w = csv.DictWriter(buf, fieldnames=cols, lineterminator='\n')
    w.writeheader()
    w.writerows(data)
    return buf.getvalue()""",
             test=r"assert json_to_csv('[{\"a\":1,\"b\":2}]') == 'a,b\n1,2\n'", bench="json_to_csv('[{\"a\":1,\"b\":2},{\"a\":3,\"b\":4}]')",
             js=r"""addBtn('JSON to CSV',function(){act(function(t){var d=JSON.parse(t),cols=[];d.forEach(function(r){Object.keys(r).forEach(function(k){if(cols.indexOf(k)<0)cols.push(k);});});function esc(v){v=v==null?'':String(v);return /[",\n]/.test(v)?'"'+v.replace(/"/g,'""')+'"':v;}return [cols.join(',')].concat(d.map(function(r){return cols.map(function(k){return esc(r[k]);}).join(',');})).join('\n');});});"""),
        feat("depth", py="""def depth(text):
    def walk(v):
        if isinstance(v, dict):
            return 1 + max([walk(x) for x in v.values()] or [0])
        if isinstance(v, list):
            return 1 + max([walk(x) for x in v] or [0])
        return 0
    return walk(json.loads(text))""", test="assert depth('{\"a\":[1,{\"b\":2}]}') == 3", bench="depth('{\"a\":[1,{\"b\":2}]}')",
             js="addBtn('Depth',function(){act(function(t){return 'Depth: '+depth(JSON.parse(t));});});"),
    ]
    return dict(
        title="JSON Formatter", desc="Format, validate and convert JSON and CSV locally in your browser.",
        py=F(JSON_PY, indent=p["indent"]),
        test="assert json.loads(format_json('{\"b\":1,\"a\":[1,2]}')) == {'b': 1, 'a': [1, 2]}\nassert format_json('[1]', 2) == '[\\n  1\\n]'",
        bench="format_json('{\"a\":[1,2,3],\"b\":{\"c\":null}}')",
        html=('<textarea id="in" aria-label="Input" placeholder=\'{"hello":"world"}\'></textarea>\n<div class="row" id="btns"></div>\n'
              '<textarea id="out" readonly aria-label="Output"></textarea>\n<div id="err" class="err" role="alert"></div>'),
        js=F(JSON_JS, indent=p["indent"]), tail="", feats=feats)


# --------------------------------------------------------------------------- species: encoder
ENC_PY = r"""
import base64
import codecs
import hashlib
import html
import urllib.parse
import uuid

_ENC = {}
_DEC = {}


def kinds():
    return sorted(_ENC)


def encode(kind, text):
    return _ENC[kind](text)


def decode(kind, text):
    return _DEC[kind](text)
"""

ENC_JS = r"""
var KINDS={},inp=$('in'),out=$('out'),err=$('err'),kind=$('kind');
function run(dir){
 err.textContent='';var k=KINDS[kind.value],f=k&&k[dir];
 if(!f){err.textContent='Not supported for this kind';return;}
 Promise.resolve().then(function(){return f(inp.value);}).then(function(r){out.value=r;}).catch(function(e){out.value='';err.textContent=String(e.message||e);});
}
function hexOf(b){return Array.from(new Uint8Array(b)).map(function(x){return ('0'+x.toString(16)).slice(-2);}).join('');}
addBtn('Encode',function(){run(0);});
addBtn('Decode',function(){run(1);});
"""

ENC_TAIL = r"""
Object.keys(KINDS).forEach(function(k){var o=document.createElement('option');o.value=k;o.textContent=k;kind.appendChild(o);});
"""


def sp_enc(p):
    feats = [
        feat("base64", py="_ENC['base64'] = lambda t: base64.b64encode(t.encode('utf-8')).decode('ascii')\n_DEC['base64'] = lambda t: base64.b64decode(t.encode('ascii')).decode('utf-8')",
             test="assert decode('base64', encode('base64', 'h\u00e9llo \u2713')) == 'h\u00e9llo \u2713'\nassert encode('base64', 'hi') == 'aGk='", bench="encode('base64', 'hello world')",
             js=r"""function b64e(t){var b=new TextEncoder().encode(t),s='';b.forEach(function(x){s+=String.fromCharCode(x);});return btoa(s);}
function b64d(t){var s=atob(t),b=new Uint8Array(s.length);for(var i=0;i<s.length;i++)b[i]=s.charCodeAt(i);return new TextDecoder().decode(b);}
KINDS['base64']=[b64e,b64d];"""),
        feat("url", py="_ENC['url'] = lambda t: urllib.parse.quote(t, safe='')\n_DEC['url'] = lambda t: urllib.parse.unquote(t)",
             test="assert encode('url', 'a b') == 'a%20b'\nassert decode('url', encode('url', 'a b&c=d/\u00e9')) == 'a b&c=d/\u00e9'", bench="encode('url', 'a b&c=d')",
             js="KINDS['url']=[encodeURIComponent,decodeURIComponent];"),
        feat("hex", py="_ENC['hex'] = lambda t: t.encode('utf-8').hex()\n_DEC['hex'] = lambda t: bytes.fromhex(t).decode('utf-8')",
             test="assert encode('hex', 'AB') == '4142'\nassert decode('hex', '4142') == 'AB'", bench="encode('hex', 'hello')",
             js=r"""KINDS['hex']=[function(t){return hexOf(new TextEncoder().encode(t));},function(t){return new TextDecoder().decode(new Uint8Array((t.match(/../g)||[]).map(function(h){return parseInt(h,16);})));}];"""),
        feat("rot13", py="_ENC['rot13'] = lambda t: codecs.encode(t, 'rot_13')\n_DEC['rot13'] = lambda t: codecs.decode(t, 'rot_13')",
             test="assert encode('rot13', 'Hello') == 'Uryyb'\nassert decode('rot13', 'Uryyb') == 'Hello'", bench="encode('rot13', 'Hello World')",
             js=r"""function rot(t){return t.replace(/[a-z]/gi,function(c){var b=c<='Z'?65:97;return String.fromCharCode((c.charCodeAt(0)-b+13)%26+b);});}
KINDS['rot13']=[rot,rot];"""),
        feat("html", py="_ENC['html'] = lambda t: html.escape(t)\n_DEC['html'] = lambda t: html.unescape(t)",
             test="assert encode('html', '<a&b>') == '&lt;a&amp;b&gt;'\nassert decode('html', '&lt;a&amp;b&gt;') == '<a&b>'", bench="encode('html', '<b>x</b>')",
             js=r"""KINDS['html']=[function(t){return t.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;').replace(/'/g,'&#x27;');},function(t){return t.replace(/&lt;/g,'<').replace(/&gt;/g,'>').replace(/&quot;/g,'"').replace(/&#x27;/g,"'").replace(/&amp;/g,'&');}];"""),
        feat("sha256", py="_ENC['sha256'] = lambda t: hashlib.sha256(t.encode('utf-8')).hexdigest()",
             test="assert encode('sha256', 'abc').startswith('ba7816bf')", bench="encode('sha256', 'hello')",
             js="KINDS['sha256']=[function(t){return crypto.subtle.digest('SHA-256',new TextEncoder().encode(t)).then(hexOf);}];"),
        feat("uuid", py="def new_uuid():\n    return str(uuid.uuid4())", test="assert len(new_uuid()) == 36", bench="new_uuid()",
             js="addBtn('New UUID',function(){out.value=crypto.randomUUID?crypto.randomUUID():'UUID not supported';});"),
        feat("swap", js="addBtn('Swap in/out',function(){var t=inp.value;inp.value=out.value;out.value=t;});"),
        feat("copy", js="addBtn('Copy output',function(){try{navigator.clipboard.writeText(out.value);}catch(e){err.textContent='Copy not available';}});"),
    ]
    return dict(
        title="Encoder / Decoder", desc="Base64, URL, hex, hashes and more, computed locally in your browser.",
        py=ENC_PY, test="assert _ENC\nassert kinds() == sorted(_ENC)", bench="",
        html=('<label>Kind <select id="kind"></select></label>\n<textarea id="in" aria-label="Input"></textarea>\n'
              '<div class="row" id="btns"></div>\n<textarea id="out" readonly aria-label="Output"></textarea>\n<div id="err" class="err" role="alert"></div>'),
        js=ENC_JS, tail=ENC_TAIL, feats=feats)


# --------------------------------------------------------------------------- species: text tools
TXT_PY = r"""
import re

_T = {}


def kinds():
    return sorted(_T)


def transform(kind, text):
    return _T[kind](text)
"""

TXT_JS = r"""
var T={},inp=$('in'),out=$('out'),err=$('err'),kind=$('kind');
function apply(){err.textContent='';var f=T[kind.value];if(!f){err.textContent='Choose an operation';return;}try{out.value=f(inp.value);}catch(e){err.textContent=String(e.message||e);}}
addBtn('Apply',apply);
"""

TXT_TAIL = r"""
Object.keys(T).forEach(function(k){var o=document.createElement('option');o.value=k;o.textContent=k;kind.appendChild(o);});
kind.onchange=apply;
"""


def sp_text(p):
    feats = [
        feat("upper", py="_T['upper'] = lambda t: t.upper()", test="assert transform('upper', 'abc') == 'ABC'", bench="transform('upper', 'hello world')", js="T['upper']=function(t){return t.toUpperCase();};"),
        feat("lower", py="_T['lower'] = lambda t: t.lower()", test="assert transform('lower', 'ABC') == 'abc'", js="T['lower']=function(t){return t.toLowerCase();};"),
        feat("title", py="_T['title'] = lambda t: t.title()", test="assert transform('title', 'hello world') == 'Hello World'", bench="transform('title', 'hello world')",
             js="T['title']=function(t){return t.toLowerCase().replace(/\\b\\w/g,function(c){return c.toUpperCase();});};"),
        feat("slug", py="_T['slug'] = lambda t: re.sub(r'[^a-z0-9]+', '-', t.lower()).strip('-')", test="assert transform('slug', ' Hello, World! ') == 'hello-world'",
             bench="transform('slug', 'Hello, World!')", js="T['slug']=function(t){return t.toLowerCase().replace(/[^a-z0-9]+/g,'-').replace(/^-+|-+$/g,'');};"),
        feat("sort", py="_T['sort'] = lambda t: '\\n'.join(sorted(t.split('\\n')))", test="assert transform('sort', 'b\\na\\nc') == 'a\\nb\\nc'",
             bench="transform('sort', 'b\\na\\nc')", js="T['sort']=function(t){return t.split('\\n').sort().join('\\n');};"),
        feat("dedupe", py="_T['dedupe'] = lambda t: '\\n'.join(dict.fromkeys(t.split('\\n')))", test="assert transform('dedupe', 'a\\nb\\na') == 'a\\nb'",
             js="T['dedupe']=function(t){return t.split('\\n').filter(function(x,i,a){return a.indexOf(x)===i;}).join('\\n');};"),
        feat("reverse", py="_T['reverse'] = lambda t: '\\n'.join(reversed(t.split('\\n')))", test="assert transform('reverse', 'a\\nb\\nc') == 'c\\nb\\na'",
             js="T['reverse']=function(t){return t.split('\\n').reverse().join('\\n');};"),
        feat("squeeze", py="_T['squeeze'] = lambda t: re.sub(r'\\s+', ' ', t).strip()", test="assert transform('squeeze', '  a   b \\n c ') == 'a b c'",
             js="T['squeeze']=function(t){return t.replace(/\\s+/g,' ').trim();};"),
        feat("count", py="_T['count'] = lambda t: '%d words, %d chars, %d lines' % (len(t.split()), len(t), len(t.split('\\n')))",
             test="assert transform('count', 'a b\\nc') == '3 words, 5 chars, 2 lines'", bench="transform('count', 'a b\\nc')",
             js="T['count']=function(t){return (t.trim()?t.trim().split(/\\s+/).length:0)+' words, '+t.length+' chars, '+t.split('\\n').length+' lines';};"),
    ]
    return dict(
        title="Text Tools", desc="Case conversion, slugs, line sorting and counting, all offline in your browser.",
        py=TXT_PY, test="assert _T\nassert kinds() == sorted(_T)", bench="",
        html=('<label>Operation <select id="kind"></select></label>\n<textarea id="in" aria-label="Input"></textarea>\n'
              '<div class="row" id="btns"></div>\n<textarea id="out" readonly aria-label="Output"></textarea>\n<div id="err" class="err" role="alert"></div>'),
        js=TXT_JS, tail=TXT_TAIL, feats=feats)


# --------------------------------------------------------------------------- species: color converter
COL_PY = r"""
import colorsys


def hex_to_rgb(value):
    h = value.strip().lstrip('#')
    if len(h) == 3:
        h = ''.join(c * 2 for c in h)
    if len(h) != 6:
        raise ValueError('bad hex colour')
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


def rgb_to_hex(r, g, b):
    return '#%02x%02x%02x' % (r, g, b)
"""

COL_JS = r"""
var hexIn=$('hex'),out=$('out'),err=$('err'),HOOKS=[];
function hex2rgb(v){
 var m=/^#?([0-9a-f]{3}|[0-9a-f]{6})$/i.exec(v.trim());if(!m)return null;
 var h=m[1];if(h.length===3)h=h.replace(/./g,function(c){return c+c;});
 return [parseInt(h.substr(0,2),16),parseInt(h.substr(2,2),16),parseInt(h.substr(4,2),16)];
}
function rgb2hex(c){return '#'+c.map(function(x){return ('0'+Math.max(0,Math.min(255,x)).toString(16)).slice(-2);}).join('');}
function rgb2hsl(r,g,b){
 r/=255;g/=255;b/=255;
 var mx=Math.max(r,g,b),mn=Math.min(r,g,b),h=0,s=0,l=(mx+mn)/2,d=mx-mn;
 if(d){s=l>0.5?d/(2-mx-mn):d/(mx+mn);if(mx===r)h=(g-b)/d+(g<b?6:0);else if(mx===g)h=(b-r)/d+2;else h=(r-g)/d+4;h*=60;}
 return [Math.round(h)%360,Math.round(s*100),Math.round(l*100)];
}
function hsl2rgb(h,s,l){
 s/=100;l/=100;
 var a=s*Math.min(l,1-l);
 function f(n){var k=(n+h/30)%12;return Math.round(255*(l-a*Math.max(-1,Math.min(k-3,9-k,1))));}
 return [f(0),f(8),f(4)];
}
function row(label,val,sw){
 var d=document.createElement('div');d.className='sw';
 if(sw){var s=document.createElement('span');s.className='chip';s.style.background=sw;d.appendChild(s);}
 d.appendChild(document.createTextNode(label+': '+val));out.appendChild(d);
}
function run(){
 err.textContent='';out.textContent='';
 var c=hex2rgb(hexIn.value);
 if(!c){err.textContent='Enter a valid hex colour such as #336699';return;}
 row('HEX',rgb2hex(c),rgb2hex(c));row('RGB','rgb('+c.join(', ')+')');
 HOOKS.forEach(function(h){h(c);});
}
hexIn.oninput=run;
"""


def sp_color(p):
    feats = [
        feat("hsl", py="""def rgb_to_hsl(r, g, b):
    h, l, s = colorsys.rgb_to_hls(r / 255, g / 255, b / 255)
    return round(h * 360) % 360, round(s * 100), round(l * 100)


def hsl_to_rgb(h, s, l):
    r, g, b = colorsys.hls_to_rgb(h / 360, l / 100, s / 100)
    return tuple(round(x * 255) for x in (r, g, b))""",
             test="r, g, b = hsl_to_rgb(*rgb_to_hsl(200, 100, 50))\nassert max(abs(r - 200), abs(g - 100), abs(b - 50)) <= 6",
             bench="rgb_to_hsl(200, 100, 50)",
             js="HOOKS.push(function(c){var h=rgb2hsl(c[0],c[1],c[2]);row('HSL','hsl('+h[0]+', '+h[1]+'%, '+h[2]+'%)');});"),
        feat("contrast", py="""def _lum(c):
    def ch(v):
        v /= 255
        return v / 12.92 if v <= 0.03928 else ((v + 0.055) / 1.055) ** 2.4
    r, g, b = c
    return 0.2126 * ch(r) + 0.7152 * ch(g) + 0.0722 * ch(b)


def contrast(a, b):
    la, lb = _lum(hex_to_rgb(a)), _lum(hex_to_rgb(b))
    return (max(la, lb) + 0.05) / (min(la, lb) + 0.05)""",
             test="assert abs(contrast('#000000', '#ffffff') - 21) < 1e-6", bench="contrast('#336699', '#ffffff')",
             js=r"""function lum(c){return c.map(function(v){v/=255;return v<=0.03928?v/12.92:Math.pow((v+0.055)/1.055,2.4);}).reduce(function(a,v,i){return a+v*[0.2126,0.7152,0.0722][i];},0);}
HOOKS.push(function(c){var l=lum(c);row('Contrast on white',((1.05)/(l+0.05)).toFixed(2)+':1');row('Contrast on black',((l+0.05)/0.05).toFixed(2)+':1');});"""),
        feat("complement", py="""def complement(value):
    r, g, b = hex_to_rgb(value)
    h, l, s = colorsys.rgb_to_hls(r / 255, g / 255, b / 255)
    r2, g2, b2 = colorsys.hls_to_rgb((h + 0.5) % 1.0, l, s)
    return rgb_to_hex(round(r2 * 255), round(g2 * 255), round(b2 * 255))""",
             test="assert complement('#ff0000') == '#00ffff'", bench="complement('#336699')",
             js="HOOKS.push(function(c){var h=rgb2hsl(c[0],c[1],c[2]),r=hsl2rgb((h[0]+180)%360,h[1],h[2]);row('Complement',rgb2hex(r),rgb2hex(r));});"),
        feat("shades", py="""def shades(value, n=5):
    r, g, b = hex_to_rgb(value)
    h, l, s = colorsys.rgb_to_hls(r / 255, g / 255, b / 255)
    out = []
    for i in range(n):
        r2, g2, b2 = colorsys.hls_to_rgb(h, (i + 1) / (n + 1), s)
        out.append(rgb_to_hex(round(r2 * 255), round(g2 * 255), round(b2 * 255)))
    return out""",
             test="_s = shades('#336699')\nassert len(_s) == 5 and all(len(x) == 7 for x in _s)", bench="shades('#336699')",
             js="HOOKS.push(function(c){var h=rgb2hsl(c[0],c[1],c[2]);for(var i=1;i<=5;i++){var r=hsl2rgb(h[0],h[1],Math.round(i*100/6));row('Shade '+i,rgb2hex(r),rgb2hex(r));}});"),
        feat("picker", html='<input id="pick" type="color" value="#336699" aria-label="Pick a colour">',
             js="$('pick').oninput=function(){hexIn.value=this.value;run();};"),
    ]
    return dict(
        title="Color Converter", desc="Convert colours between HEX, RGB and HSL and check contrast.",
        py=COL_PY, test="assert hex_to_rgb('#336699') == (51, 102, 153)\nassert rgb_to_hex(51, 102, 153) == '#336699'\nassert hex_to_rgb('fff') == (255, 255, 255)",
        bench="hex_to_rgb('#336699')",
        html='<div class="row"><input id="hex" type="text" value="#336699" aria-label="Hex colour"></div>\n<div id="out"></div>\n<div id="err" class="err" role="alert"></div>',
        js=COL_JS, tail="run();", feats=feats)


SPECIES_NAMES = ("unit_converter", "calculator", "json_formatter", "encoder", "text_tools", "color_converter")
BUILDERS = (sp_unit, sp_calc, sp_json, sp_enc, sp_text, sp_color)


# --------------------------------------------------------------------------- synthesis + evaluation
def synthesize(seed: int) -> dict:
    p = decode(seed)
    spec = BUILDERS[p["si"]](p)
    allf = spec["feats"]
    sel = [f for i, f in enumerate(allf) if (p["mask"] >> i) & 1] or [allf[0]]
    slot = "%s_%s" % (SPECIES_NAMES[p["si"]], NICHES[p["niche"]])
    tests = [t for t in [spec["test"]] + [f["test"] for f in sel] if t.strip()]
    pys = [spec["py"].strip("\n")] + [f["py"].strip("\n") for f in sel if f["py"].strip()]
    py = ("# Generated by swarm_engine.py | seed=%d | slot=%s\n" % (seed, slot) + "\n\n".join(pys) +
          "\n\n\ndef _selftest():\n" + textwrap.indent("\n".join(tests) or "pass", "    ") +
          "\n\n\nif __name__ == '__main__':\n    _selftest()\n    print('ok')\n")
    body = spec["html"] + "\n" + "\n".join(f["html"] for f in sel if f["html"])
    js = "\n".join([spec["js"]] + [f["js"] for f in sel if f["js"]] + [spec["tail"]])
    title = "%s \u00b7 %s" % (spec["title"], NICHES[p["niche"]].title())
    page = shell(p, title, spec["desc"], body, js)
    benches = [b for b in [spec["bench"]] + [f["bench"] for f in sel] if b]
    return dict(p=p, slot=slot, py=py, html=page, js=js, jsfull=PRELUDE + js, title=title, nfeat=len(sel), benches=benches)


VOID = {"meta", "br", "input", "link", "img", "hr"}


class Chk(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.stack, self.err, self.ids = [], None, set()

    def handle_starttag(self, tag, attrs):
        i = dict(attrs).get("id")
        if i:
            if i in self.ids:
                self.err = self.err or "duplicate id " + i
            self.ids.add(i)
        if tag not in VOID:
            self.stack.append(tag)

    def handle_endtag(self, tag):
        if not self.stack or self.stack.pop() != tag:
            self.err = self.err or "tag mismatch " + tag


def js_ok(js: str) -> bool:
    if not NODE:
        return True
    fd, path = tempfile.mkstemp(suffix=".js")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(js)
        return subprocess.run([NODE, "--check", path], capture_output=True, timeout=20).returncode == 0
    except Exception:
        return False
    finally:
        try:
            os.unlink(path)
        except OSError:
            pass


def evaluate(seed: int) -> dict:
    try:
        g = synthesize(seed)
        bg, fg, _, _ = palette(g["p"])
        ct = wcag(bg, fg)
        if ct < 4.5:
            raise ValueError("contrast %.2f" % ct)
        compile(g["py"], "<candidate>", "exec")
        ns = {"__name__": "candidate"}
        exec(compile(g["py"], "<candidate>", "exec"), ns)
        ns["_selftest"]()
        chk = Chk()
        chk.feed(g["html"])
        chk.close()
        if chk.err or chk.stack:
            raise ValueError(chk.err or "unclosed tags")
        if set(re.findall(r"\$\('([^']+)'\)", g["js"])) - chk.ids:
            raise ValueError("script references missing element")
        if not js_ok(g["jsfull"]):
            raise ValueError("javascript syntax error")
        total = 0.0
        for b in g["benches"]:
            code = compile(b, "<bench>", "eval")
            total += min(timeit.repeat(lambda c=code: eval(c, ns), number=40, repeat=3)) / 40
        us = (total / len(g["benches"]) * 1e6) if g["benches"] else 50.0
        score = 1000 + 40 * g["nfeat"] + 10 * min(ct, 15) + 200 / (1 + us / 20) - len(g["html"]) / 500
        return dict(ok=True, seed=seed, slot=g["slot"], py=g["py"], html=g["html"], score=round(score, 3),
                    title=g["title"], nfeat=g["nfeat"])
    except Exception as exc:  # noqa: BLE001 - any failure discards the candidate
        return dict(ok=False, seed=seed, err=repr(exc)[:160])


# --------------------------------------------------------------------------- state
def default_state() -> dict:
    return {"version": 1, "population": START, "tick": 0, "generation": 0, "champions": {}, "pool": [],
            "stats": {"spawned": 0, "passed": 0, "failed": 0, "promoted": 0}, "runs": 0, "updated": 0}


def load_state() -> dict:
    st = default_state()
    if STATE.exists():
        try:
            raw = json.loads(STATE.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                st.update(raw)
                st["stats"] = {**default_state()["stats"], **st.get("stats", {})}
        except Exception:
            shutil.copy(STATE, STATE.with_suffix(".corrupt"))
    st["population"] = min(max(int(st.get("population", START)), START), CEILING)
    return st


def save_state(st: dict) -> None:
    st["updated"] = int(time.time())
    tmp = STATE.with_suffix(".tmp")
    tmp.write_text(json.dumps(st, separators=(",", ":"), sort_keys=True), encoding="utf-8")
    os.replace(tmp, STATE)


def disk_bytes() -> int:
    total = STATE.stat().st_size if STATE.exists() else 0
    for base in (DOCS, MODS):
        if base.exists():
            total += sum(f.stat().st_size for f in base.rglob("*") if f.is_file())
    return total


# --------------------------------------------------------------------------- swarm
class Swarm:
    def __init__(self, state: dict):
        self.s = state
        self.rng = random.Random(time.time_ns() ^ (state["tick"] << 7))
        self.fit: dict[int, float] = {}
        for c in state["champions"].values():
            self.fit[c["seed"]] = c["score"]
        for seed, score in state["pool"]:
            self.fit[seed] = score
        self.el: list[int] = []
        self.refresh_elites()
        self.agents = array.array("Q")
        while len(self.agents) < state["population"]:
            self.agents.append(self.offspring())

    def refresh_elites(self) -> None:
        self.el = [e[0] for e in self.s["pool"]] or [c["seed"] for c in self.s["champions"].values()]

    def pick(self) -> int:
        r = self.rng
        if self.el and (r.random() < 0.5 or not len(self.agents)):
            return r.choice(self.el)
        if len(self.agents):
            return self.agents[r.randrange(len(self.agents))]
        return r.getrandbits(64)

    def offspring(self) -> int:
        r = self.rng
        if r.random() < 0.05:
            return r.getrandbits(64)
        a = self.pick()
        c = cross(a, self.pick(), r) if r.random() < 0.6 else a
        return mutate(c, r)

    def grow(self) -> None:
        pop = self.s["population"]
        if pop < CEILING:
            target = min(CEILING, math.ceil(pop * GROWTH))
            for _ in range(target - pop):
                self.agents.append(self.offspring())
            self.s["stats"]["spawned"] += target - pop
            self.s["population"] = target
        else:
            self.compact()
        self.s["tick"] += 1

    def compact(self) -> None:
        r, ag, fit, n = self.rng, self.agents, self.fit, len(self.agents)
        for _ in range(max(1, n // 20)):
            i, j = r.randrange(n), r.randrange(n)
            if fit.get(ag[i], 0.0) < fit.get(ag[j], 0.0):
                i, j = j, i
            ag[j] = mutate(cross(ag[i], ag[r.randrange(n)], r), r) if r.random() < 0.5 else mutate(ag[i], r)
        if len(fit) > 20000:
            keep = {e[0] for e in self.s["pool"]} | {c["seed"] for c in self.s["champions"].values()}
            top = dict(sorted(fit.items(), key=lambda kv: -kv[1])[:10000])
            top.update({k: fit[k] for k in keep if k in fit})
            self.fit = top

    def candidates(self, k: int) -> list[int]:
        r, out = self.rng, []
        for _ in range(k):
            s = self.pick() if r.random() > 0.35 else mutate(cross(self.pick(), self.pick(), r), r)
            for _ in range(6):
                if s not in self.fit and s not in out:
                    break
                s = mutate(s, r)
            out.append(s)
        return out

    def update_pool(self, seed: int, score: float) -> None:
        pool = [e for e in self.s["pool"] if e[0] != seed] + [[seed, score]]
        pool.sort(key=lambda e: -e[1])
        self.s["pool"] = pool[:64]
        self.refresh_elites()

    def promote(self, res: dict) -> bool:
        slot = res["slot"]
        targets = [(MODS / (slot + ".py"), res["py"]), (TOOLS / (slot + ".html"), res["html"])]
        backups = []
        try:
            for path, data in targets:
                path.parent.mkdir(parents=True, exist_ok=True)
                backups.append((path, path.read_bytes() if path.exists() else None))
                tmp = path.with_name(path.name + ".tmp")
                tmp.write_text(data, encoding="utf-8")
                os.replace(tmp, path)
            compile((MODS / (slot + ".py")).read_text(encoding="utf-8"), slot, "exec")
            if "<!DOCTYPE html>" not in (TOOLS / (slot + ".html")).read_text(encoding="utf-8")[:40]:
                raise ValueError("bad html write")
            return True
        except Exception:
            for path, old in backups:
                try:
                    if old is None:
                        path.unlink(missing_ok=True)
                    else:
                        path.write_bytes(old)
                except OSError:
                    pass
            return False

    def absorb(self, res: dict) -> None:
        st = self.s["stats"]
        seed = res["seed"]
        if not res["ok"]:
            st["failed"] += 1
            self.fit[seed] = 0.0
            return
        st["passed"] += 1
        self.fit[seed] = res["score"]
        self.update_pool(seed, res["score"])
        cur = self.s["champions"].get(res["slot"])
        if (cur is None or res["score"] > cur["score"]) and self.promote(res):
            self.s["champions"][res["slot"]] = {"seed": seed, "score": res["score"], "gen": self.s["generation"],
                                               "title": res["title"], "features": res["nfeat"]}
            st["promoted"] += 1
            self.refresh_elites()
            log("promoted %s score=%.1f" % (res["slot"], res["score"]))

    def enforce_disk(self) -> None:
        if disk_bytes() <= DISK_SOFT:
            return
        for slot, _ in sorted(self.s["champions"].items(), key=lambda kv: kv[1]["score"]):
            (MODS / (slot + ".py")).unlink(missing_ok=True)
            (TOOLS / (slot + ".html")).unlink(missing_ok=True)
            del self.s["champions"][slot]
            if disk_bytes() <= DISK_SOFT:
                break
        self.refresh_elites()

    def write_index(self) -> None:
        st = self.s
        rows = "".join(
            '<li><a href="tools/%s.html">%s</a> <small>score %.1f \u00b7 %d features</small></li>\n'
            % (htmllib.escape(slot), htmllib.escape(c["title"]), c["score"], c["features"])
            for slot, c in sorted(st["champions"].items()))
        page = (
            "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n"
            "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">\n<title>Swarm Tools</title>\n"
            "<style>:root{color-scheme:light dark}body{font:16px/1.6 system-ui,sans-serif;max-width:760px;margin:2rem auto;padding:0 1rem}"
            "li{margin:.35rem 0}small{opacity:.8}</style>\n</head>\n<body>\n<h1>Swarm Tools</h1>\n"
            "<p>Population %s \u00b7 generation %d \u00b7 %d tools evolved</p>\n<ul>\n%s</ul>\n</body>\n</html>\n"
            % (format(st["population"], ","), st["generation"], len(st["champions"]), rows))
        DOCS.mkdir(parents=True, exist_ok=True)
        tmp = DOCS / "index.html.tmp"
        tmp.write_text(page, encoding="utf-8")
        os.replace(tmp, DOCS / "index.html")
        (DOCS / ".nojekyll").touch()

    def checkpoint(self) -> None:
        self.enforce_disk()
        self.write_index()
        save_state(self.s)


# --------------------------------------------------------------------------- async loops
async def heartbeat(sw: Swarm, stop: asyncio.Event) -> None:
    loop = asyncio.get_running_loop()
    nxt = loop.time() + TICK
    while not stop.is_set():
        try:
            await asyncio.wait_for(stop.wait(), timeout=max(0.0, nxt - loop.time()))
        except asyncio.TimeoutError:
            pass
        if stop.is_set():
            break
        nxt += TICK
        try:
            sw.grow()
            st = sw.s["stats"]
            log("tick=%d pop=%s gen=%d tools=%d passed=%d failed=%d promoted=%d disk=%.1fMB" % (
                sw.s["tick"], format(sw.s["population"], ","), sw.s["generation"], len(sw.s["champions"]),
                st["passed"], st["failed"], st["promoted"], disk_bytes() / 1048576))
        except Exception as exc:  # noqa: BLE001
            log("heartbeat error: %r" % exc)


async def evolver(sw: Swarm, stop: asyncio.Event, pool: cf.Executor) -> None:
    loop = asyncio.get_running_loop()
    while not stop.is_set():
        try:
            k = min(48, max(4, sw.s["population"] // 25))
            seeds = sw.candidates(k)
            results = await asyncio.gather(*[loop.run_in_executor(pool, evaluate, s) for s in seeds])
            for res in results:
                sw.absorb(res)
            sw.s["generation"] += 1
            await asyncio.sleep(0)
        except Exception as exc:  # noqa: BLE001
            log("evolver error: %r" % exc)
            await asyncio.sleep(1)


async def checkpointer(sw: Swarm, stop: asyncio.Event) -> None:
    while not stop.is_set():
        try:
            await asyncio.wait_for(stop.wait(), timeout=CHECKPOINT_EVERY)
        except asyncio.TimeoutError:
            pass
        try:
            sw.checkpoint()
        except Exception as exc:  # noqa: BLE001
            log("checkpoint error: %r" % exc)


async def amain() -> None:
    for d in (DOCS, TOOLS, MODS):
        d.mkdir(parents=True, exist_ok=True)
    (MODS / "__init__.py").touch()
    st = load_state()
    st["runs"] += 1
    sw = Swarm(st)
    log("start run=%d population=%s champions=%d node=%s runtime=%ds" % (
        st["runs"], format(st["population"], ","), len(st["champions"]), bool(NODE), RUNTIME))
    stop = asyncio.Event()
    loop = asyncio.get_running_loop()
    for sig in (signal.SIGINT, signal.SIGTERM):
        try:
            loop.add_signal_handler(sig, stop.set)
        except (NotImplementedError, RuntimeError):
            pass
    pool = cf.ThreadPoolExecutor(max_workers=2)
    tasks = [asyncio.create_task(heartbeat(sw, stop)), asyncio.create_task(evolver(sw, stop, pool)),
             asyncio.create_task(checkpointer(sw, stop))]
    try:
        await asyncio.wait_for(stop.wait(), timeout=RUNTIME)
    except asyncio.TimeoutError:
        pass
    stop.set()
    await asyncio.gather(*tasks, return_exceptions=True)
    pool.shutdown(wait=True)
    sw.checkpoint()
    log("stopped population=%s generation=%d tools=%d" % (
        format(sw.s["population"], ","), sw.s["generation"], len(sw.s["champions"])))


if __name__ == "__main__":
    asyncio.run(amain())
