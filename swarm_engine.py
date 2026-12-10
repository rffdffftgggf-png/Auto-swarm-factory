#!/usr/bin/env python3
"""swarm_engine.py - API-free tool catalog + self-evolving software factory (Python stdlib only)."""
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
from itertools import permutations
from html.parser import HTMLParser
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent
STATE = ROOT / "state.json"
DOCS = ROOT / "docs"
TOOLS = DOCS / "tools"
MODS = ROOT / "modules"

TICK = 10.0
GROWTH = 1.50
START = 250
CEILING = 1000000
RUNTIME = int(os.environ.get("RUNTIME_SECONDS", "18000"))
CHECKPOINT_EVERY = 60
DISK_SOFT = 450 * 1024 * 1024
CATALOG_LIMIT = 400 * 1024 * 1024
WORKERS = min(32, (os.cpu_count() or 2) * 4)
BATCH = min(1024, max(512, WORKERS * 64))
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
             js=r"""addBtn('CSV to JSON',function(){act(function(t){var r=parseCSV(t),h=r.sh
