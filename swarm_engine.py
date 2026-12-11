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
GROWTH = 1.10
START = 10
# GROWTH compounds every TICK seconds, so a literal "no ceiling" doubles population in ~73s and
# overflows any machine's RAM within minutes of starting a run. CEILING is raised far past what a
# run will reach in practice (100,000,000 agents ~ 800MB as a raw array) instead of removed outright,
# so the process keeps growing hard without an out-of-memory crash wiping all progress.
CEILING = 100_000_000
RUNTIME = int(os.environ.get("RUNTIME_SECONDS", "7200"))  # 2 hours: run completes, finalizes and saves automatically
CHECKPOINT_EVERY = 60
# Disk caps stay as real caps, not removed: filling the runner's disk crashes the whole job (and the
# commit step after it) instead of just slowing it down, which would lose every bit of progress made
# this run. Raised well past the previous 400-450MB to give far more headroom on a typical ~14GB runner.
DISK_SOFT = 10_000 * 1024 * 1024
CATALOG_LIMIT = 8_000 * 1024 * 1024
WORKERS = (os.cpu_count() or 2) * 4  # no hardcoded ceiling: scales with however many CPUs the runner has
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
    # slot used to be just species_niche (6 x 8 = 48 possible values, a hard ceiling on champions
    # no matter how long the swarm ran). A mask-only fix still left a fixed number of slots (a
    # few thousand), which is still a ceiling, just a bigger one. So slot is now built from almost
    # the whole decoded genome (feature mask, font, decimal places, corner radius, indent style) -
    # there is no longer any fixed slot count at all. The only real ceiling left is disk space
    # (DISK_SOFT / CATALOG_LIMIT above): once that's hit, enforce_disk() prunes the lowest-scoring
    # champions to make room, which is a limit tied to actual bytes on disk, not an arbitrary count.
    relevant_mask = p["mask"] & ((1 << len(allf)) - 1)
    slot = "%s_%s_%x_%d_%d_%d_%d" % (SPECIES_NAMES[p["si"]], NICHES[p["niche"]], relevant_mask,
                                      p["font"], p["dec"], p["radius"], p["indent"])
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


# --------------------------------------------------------------------------- catalog
class Tool(NamedTuple):
    slug: str
    title: str
    cat: str
    kind: str
    params: dict


# ------------------------------------------------------------------ unit blueprints
PREFIX = {"pico": 1e-12, "nano": 1e-9, "micro": 1e-6, "milli": 1e-3, "centi": 1e-2, "deci": 1e-1,
          "deca": 10.0, "hecto": 100.0, "kilo": 1e3, "mega": 1e6, "giga": 1e9, "tera": 1e12, "peta": 1e15}


def U(base: str, prefixes: str = "", extra: str = "") -> dict:
    """Units as {name: factor}. extra is 'name=expression' pairs (trusted constants)."""
    units = {p + base: PREFIX[p] for p in prefixes.split()}
    if base:
        units[base] = 1.0
    for item in extra.split():
        name, expr = item.split("=")
        units[name] = float(eval(expr, {"__builtins__": {}}, {"pi": math.pi}))
    return units


DOMAINS = {
    "Length": U("meter", "pico nano micro milli centi deci deca hecto kilo mega",
                "inch=.0254 foot=.3048 yard=.9144 mile=1609.344 nautical-mile=1852 astronomical-unit=149597870700 "
                "light-year=9460730472580800 parsec=3.0856775814913673e16 thou=.0000254 fathom=1.8288 chain=20.1168 "
                "furlong=201.168 rod=5.0292 angstrom=1e-10"),
    "Mass": U("gram", "nano micro milli centi deci deca hecto kilo",
              "metric-ton=1e6 pound=453.59237 ounce=28.349523125 stone=6350.29318 carat=.2 grain=.06479891 "
              "short-ton=907184.74 long-ton=1016046.9088 slug=14593.90294 dram=1.7718451953125 "
              "troy-ounce=31.1034768 troy-pound=373.2417216 atomic-mass-unit=1.66053906660e-24"),
    "Volume": U("liter", "micro milli centi deci hecto kilo",
                "us-gallon=3.785411784 imperial-gallon=4.54609 us-quart=.946352946 imperial-quart=1.1365225 "
                "us-pint=.473176473 imperial-pint=.56826125 us-cup=.2365882365 us-fluid-ounce=.0295735295625 "
                "imperial-fluid-ounce=.0284130625 tablespoon=.01478676478125 teaspoon=.00492892159375 "
                "oil-barrel=158.987294928 cubic-inch=.016387064 cubic-foot=28.316846592 cubic-yard=764.554857984"),
    "Area": U("", "", "square-millimeter=1e-6 square-centimeter=1e-4 square-decimeter=.01 square-meter=1 are=100 "
                      "hectare=1e4 square-kilometer=1e6 square-inch=.00064516 square-foot=.09290304 "
                      "square-yard=.83612736 acre=4046.8564224 square-mile=2589988.110336 "
                      "square-nautical-mile=3429904 rood=1011.7141056 barn=1e-28"),
    "Time": U("second", "pico nano micro milli",
              "minute=60 hour=3600 day=86400 week=604800 fortnight=1209600 month=2629746 year=31556952 "
              "decade=315569520 century=3155695200 millennium=31556952000"),
    "Speed": U("", "", "meter-per-second=1 centimeter-per-second=.01 kilometer-per-second=1000 "
                       "kilometer-per-hour=1/3.6 mile-per-hour=.44704 mile-per-second=1609.344 foot-per-second=.3048 "
                       "foot-per-minute=.00508 inch-per-second=.0254 meter-per-minute=1/60 knot=1852/3600 "
                       "mach=340.29 speed-of-light=299792458"),
    "Pressure": U("pascal", "kilo mega giga",
                  "bar=1e5 millibar=100 atmosphere=101325 psi=6894.757293168 ksi=6894757.293168 "
                  "mmhg=133.322387415 inhg=3386.389 torr=101325/760 mm-water=9.80665 inch-water=249.08891 "
                  "kgf-per-cm2=98066.5 psf=47.88025898"),
    "Energy": U("joule", "milli kilo mega giga tera",
                "calorie=4.184 kilocalorie=4184 watt-hour=3600 kilowatt-hour=3.6e6 megawatt-hour=3.6e9 "
                "gigawatt-hour=3.6e12 electronvolt=1.602176634e-19 kiloelectronvolt=1.602176634e-16 "
                "megaelectronvolt=1.602176634e-13 btu=1055.05585262 therm=105505585.262 foot-pound=1.3558179483 erg=1e-7"),
    "Power": U("watt", "micro milli kilo mega giga tera",
               "horsepower=745.69987158 metric-horsepower=735.49875 btu-per-hour=.29307107 "
               "foot-pound-per-second=1.3558179483 kilocalorie-per-hour=1.163 calorie-per-second=4.184 "
               "ton-of-refrigeration=3516.8528 erg-per-second=1e-7"),
    "Force": U("newton", "micro milli kilo mega",
               "dyne=1e-5 kilogram-force=9.80665 pound-force=4.4482216152605 ounce-force=.27801385 "
               "kip=4448.2216152605 poundal=.138254954376 ton-force=9806.65"),
    "Data": U("", "", "bit=1 kilobit=1e3 megabit=1e6 gigabit=1e9 terabit=1e12 petabit=1e15 byte=8 kilobyte=8e3 "
                      "megabyte=8e6 gigabyte=8e9 terabyte=8e12 petabyte=8e15 kibibyte=8*2**10 mebibyte=8*2**20 "
                      "gibibyte=8*2**30 tebibyte=8*2**40 pebibyte=8*2**50 kibibit=2**10 mebibit=2**20 gibibit=2**30 nibble=4"),
    "Data Rate": U("", "", "bit-per-second=1 kilobit-per-second=1e3 megabit-per-second=1e6 gigabit-per-second=1e9 "
                           "terabit-per-second=1e12 byte-per-second=8 kilobyte-per-second=8e3 megabyte-per-second=8e6 "
                           "gigabyte-per-second=8e9 kibibyte-per-second=8192 mebibyte-per-second=8*2**20 "
                           "gibibyte-per-second=8*2**30 terabyte-per-hour=8e12/3600 gigabyte-per-hour=8e9/3600 "
                           "gigabyte-per-day=8e9/86400 terabyte-per-day=8e12/86400 megabyte-per-minute=8e6/60"),
    "Frequency": U("hertz", "micro milli kilo mega giga tera",
                   "rpm=1/60 revolution-per-hour=1/3600 radian-per-second=1/(2*pi)"),
    "Angle": U("", "", "degree=1 radian=180/pi gradian=.9 arcminute=1/60 arcsecond=1/3600 turn=360 "
                       "milliradian=.18/pi nato-mil=.05625 quadrant=90 sextant=60"),
    "Torque": U("", "", "newton-meter=1 millinewton-meter=.001 kilonewton-meter=1000 newton-centimeter=.01 "
                        "pound-foot=1.3558179483 pound-inch=.112984829 ounce-inch=.0070615518 "
                        "kilogram-force-meter=9.80665 kilogram-force-centimeter=.0980665 dyne-centimeter=1e-7"),
    "Density": U("", "", "kilogram-per-cubic-meter=1 gram-per-cubic-centimeter=1000 milligram-per-liter=.001 "
                         "pound-per-cubic-foot=16.01846337 pound-per-cubic-inch=27679.90471 "
                         "pound-per-us-gallon=119.8264273 pound-per-imperial-gallon=99.77637 "
                         "ounce-per-cubic-inch=1729.994044 slug-per-cubic-foot=515.3788184"),
    "Flow": U("", "", "cubic-meter-per-second=1 cubic-meter-per-minute=1/60 cubic-meter-per-hour=1/3600 "
                      "liter-per-second=.001 liter-per-minute=.001/60 liter-per-hour=.001/3600 "
                      "milliliter-per-minute=1e-6/60 us-gpm=.003785411784/60 us-gph=.003785411784/3600 "
                      "imperial-gpm=.00454609/60 cfm=.028316846592/60 cfs=.028316846592 "
                      "barrel-per-day=.158987294928/86400 megaliter-per-day=1000/86400"),
    "Mass Flow": U("", "", "kilogram-per-second=1 kilogram-per-minute=1/60 kilogram-per-hour=1/3600 "
                           "gram-per-second=.001 gram-per-minute=.001/60 ton-per-hour=1000/3600 ton-per-day=1000/86400 "
                           "pound-per-second=.45359237 pound-per-minute=.45359237/60 pound-per-hour=.45359237/3600"),
    "Voltage": U("volt", "micro milli kilo mega"),
    "Current": U("ampere", "nano micro milli kilo"),
    "Resistance": U("ohm", "micro milli kilo mega giga"),
    "Capacitance": U("farad", "pico nano micro milli"),
    "Inductance": U("henry", "nano micro milli"),
    "Charge": U("coulomb", "nano micro milli", "amp-hour=3600 milliamp-hour=3.6 elementary-charge=1.602176634e-19"),
    "Radioactivity": U("becquerel", "kilo mega giga tera", "curie=3.7e10 millicurie=3.7e7 microcurie=3.7e4 nanocurie=37"),
    "Absorbed Dose": U("gray", "micro milli centi", "rad-dose=.01 millirad-dose=1e-5"),
    "Equivalent Dose": U("sievert", "micro milli", "rem=.01 millirem=1e-5"),
    "Illuminance": U("lux", "kilo", "foot-candle=10.763910417 phot=1e4"),
    "Luminance": U("", "", "candela-per-square-meter=1 foot-lambert=3.4262590996 lambert=3183.0988618 stilb=1e4"),
    "Magnetic Flux Density": U("tesla", "nano micro milli", "gauss=1e-4 kilogauss=.1"),
    "Acceleration": U("", "", "meter-per-second-squared=1 centimeter-per-second-squared=.01 "
                              "foot-per-second-squared=.3048 inch-per-second-squared=.0254 standard-gravity=9.80665 "
                              "kph-per-second=1/3.6 mph-per-second=.44704"),
    "Viscosity": U("", "", "pascal-second=1 millipascal-second=.001 poise=.1 pound-per-foot-second=1.4881639 reyn=6894.757293"),
    "Kinematic Viscosity": U("", "", "square-meter-per-second=1 centistokes=1e-6 stokes=1e-4 "
                                     "square-foot-per-second=.09290304 square-inch-per-second=.00064516"),
}

# value_in_base = factor * v + offset (or factor / v when inverse)
SPECIAL = {
    "Temperature": {"celsius": (1, 273.15, 0), "fahrenheit": (5 / 9, 459.67 * 5 / 9, 0), "kelvin": (1, 0, 0),
                    "rankine": (5 / 9, 0, 0), "reaumur": (1.25, 273.15, 0)},
    "Fuel Economy": {"kilometer-per-liter": (1, 0, 0), "us-mpg": (0.425143707, 0, 0),
                     "imperial-mpg": (0.35400619, 0, 0), "mile-per-liter": (1.609344, 0, 0),
                     "liter-per-100-km": (100, 0, 1)},
}

ZONES = """Pacific/Honolulu America/Anchorage America/Los_Angeles America/Vancouver America/Phoenix America/Denver
America/Chicago America/Mexico_City America/Guatemala America/New_York America/Toronto America/Bogota America/Lima
America/Havana America/Panama America/Caracas America/Halifax America/Santiago America/La_Paz America/Sao_Paulo
America/Argentina/Buenos_Aires America/Montevideo America/St_Johns Atlantic/Azores Atlantic/Reykjavik Europe/London
Europe/Dublin Europe/Lisbon Africa/Casablanca Africa/Lagos Africa/Accra Africa/Algiers Europe/Paris Europe/Berlin
Europe/Madrid Europe/Rome Europe/Amsterdam Europe/Brussels Europe/Zurich Europe/Stockholm Europe/Oslo
Europe/Copenhagen Europe/Vienna Europe/Warsaw Europe/Prague Europe/Budapest Europe/Athens Europe/Helsinki
Europe/Bucharest Europe/Kyiv Africa/Cairo Africa/Johannesburg Africa/Nairobi Europe/Istanbul Europe/Moscow
Asia/Jerusalem Asia/Beirut Asia/Amman Asia/Baghdad Asia/Riyadh Asia/Qatar Asia/Kuwait Asia/Tehran Asia/Dubai
Asia/Muscat Asia/Baku Asia/Tbilisi Asia/Yerevan Asia/Kabul Asia/Karachi Asia/Tashkent Asia/Kolkata Asia/Colombo
Asia/Kathmandu Asia/Dhaka Asia/Almaty Asia/Yangon Asia/Bangkok Asia/Ho_Chi_Minh Asia/Jakarta Asia/Kuala_Lumpur
Asia/Singapore Asia/Manila Asia/Hong_Kong Asia/Shanghai Asia/Taipei Australia/Perth Asia/Seoul Asia/Tokyo
Australia/Darwin Australia/Adelaide Australia/Brisbane Australia/Sydney Australia/Melbourne Pacific/Guam
Pacific/Port_Moresby Pacific/Noumea Pacific/Auckland Pacific/Fiji""".split()

# ------------------------------------------------------------------ formula blueprints
# slug ~ category ~ title ~ var=Label:default,... ~ Label::js ;; Label::js
CALCS = r"""
emi~Finance~Loan EMI Calculator~P=Loan amount:500000,r=Annual rate %:9,n=Months:60~Monthly EMI::r?P*r/1200*pow(1+r/1200,n)/(pow(1+r/1200,n)-1):P/n ;; Total payment::r?n*P*r/1200*pow(1+r/1200,n)/(pow(1+r/1200,n)-1):P
sip~Finance~SIP Returns Calculator~P=Monthly investment:5000,r=Annual return %:12,n=Months:120~Future value::r?P*(pow(1+r/1200,n)-1)/(r/1200)*(1+r/1200):P*n ;; Invested::P*n
lumpsum~Finance~Lump Sum Growth Calculator~P=Principal:100000,r=Annual return %:10,y=Years:5~Future value::P*pow(1+r/100,y)
cagr~Finance~CAGR Calculator~a=Start value:100000,b=End value:200000,y=Years:5~CAGR %::(pow(b/a,1/y)-1)*100
simple-interest~Finance~Simple Interest Calculator~P=Principal:10000,r=Rate %:8,y=Years:3~Interest::P*r*y/100 ;; Total::P+P*r*y/100
compound-interest~Finance~Compound Interest Calculator~P=Principal:10000,r=Rate %:8,y=Years:3,m=Periods per year:12~Total::P*pow(1+r/100/m,m*y) ;; Interest::P*pow(1+r/100/m,m*y)-P
rule-72~Finance~Rule of 72 Doubling Time~r=Rate %:8~Years to double (rule)::72/r ;; Exact years::log(2)/log(1+r/100)
margin~Business~Profit Margin Calculator~c=Cost:80,p=Price:100~Profit::p-c ;; Margin %::(p-c)/p*100 ;; Markup %::(p-c)/c*100
markup~Business~Price From Markup Calculator~c=Cost:80,m=Markup %:25~Selling price::c*(1+m/100)
price-margin~Business~Price From Target Margin~c=Cost:80,m=Margin %:20~Selling price::c/(1-m/100)
discount~Business~Discount Calculator~p=List price:1000,d=Discount %:15~Final price::p*(1-d/100) ;; You save::p*d/100
double-discount~Business~Stacked Discount Calculator~p=List price:1000,a=First %:20,b=Second %:10~Final price::p*(1-a/100)*(1-b/100) ;; Effective %::(1-(1-a/100)*(1-b/100))*100
roi~Business~ROI Calculator~c=Invested:10000,v=Returned:13000~ROI %::(v-c)/c*100 ;; Gain::v-c
break-even~Business~Break Even Calculator~F=Fixed costs:50000,p=Price per unit:100,v=Variable cost per unit:60~Units::ceil(F/(p-v)) ;; Revenue::ceil(F/(p-v))*p
gst-add~Business~GST Add Calculator~a=Net amount:1000,g=GST %:18~GST::a*g/100 ;; Gross::a*(1+g/100)
gst-remove~Business~GST Reverse Calculator~a=Gross amount:1180,g=GST %:18~Net::a/(1+g/100) ;; GST::a-a/(1+g/100)
dep-straight~Business~Straight Line Depreciation~c=Cost:100000,s=Salvage:10000,n=Life years:5~Per year::(c-s)/n
dep-declining~Business~Declining Balance Depreciation~c=Cost:100000,r=Rate %:20,y=Years elapsed:3~Book value::c*pow(1-r/100,y) ;; Total depreciation::c-c*pow(1-r/100,y)
salary~Business~Take Home Salary Calculator~g=Annual gross:1200000,t=Tax %:10,d=Other annual deductions:30000~Annual net::g*(1-t/100)-d ;; Monthly net::(g*(1-t/100)-d)/12
hourly-salary~Business~Hourly to Annual Salary~h=Hourly rate:25,w=Hours per week:40,k=Weeks per year:52~Annual::h*w*k ;; Monthly::h*w*k/12
eoq~Warehouse~EOQ Calculator~D=Annual demand:12000,S=Cost per order:500,H=Holding cost per unit:20~EOQ::sqrt(2*D*S/H) ;; Orders per year::D/sqrt(2*D*S/H)
reorder-point~Warehouse~Reorder Point Calculator~d=Daily demand:40,L=Lead time days:7,s=Safety stock:100~Reorder point::d*L+s
safety-stock~Warehouse~Safety Stock Calculator~a=Max daily use:60,L=Max lead days:10,d=Avg daily use:40,l=Avg lead days:7~Safety stock::a*L-d*l
safety-stock-service~Warehouse~Service Level Safety Stock~z=Z score:1.65,s=Demand std dev per day:12,L=Lead time days:7~Safety stock::z*s*sqrt(L)
cbm~Warehouse~CBM Calculator~l=Length cm:60,w=Width cm:40,h=Height cm:40,q=Cartons:10~Total CBM::l*w*h*q/1e6
volumetric~Warehouse~Volumetric Weight Calculator~l=Length cm:60,w=Width cm:40,h=Height cm:40,k=Divisor:5000,a=Actual kg:15~Volumetric kg::l*w*h/k ;; Chargeable kg::max(a,l*w*h/k)
inventory-turnover~Warehouse~Inventory Turnover~c=Cost of goods sold:900000,i=Average inventory:150000~Turnover::c/i ;; Days on hand::365*i/c
kwh~Warehouse~Electricity kWh Cost Calculator~w=Load watts:1500,h=Hours per day:8,d=Days:30,r=Rate per kWh:8~kWh::w*h*d/1000 ;; Cost::w*h*d/1000*r
three-phase~Warehouse~Three Phase Power Load~v=Line volts:415,i=Amps:20,f=Power factor:0.85~kW::sqrt(3)*v*i*f/1000 ;; kVA::sqrt(3)*v*i/1000
pallet-fit~Warehouse~Pallet Layer Fit Calculator~L=Pallet length:120,W=Pallet width:100,l=Box length:30,w=Box width:20~Boxes per layer::max(floor(L/l)*floor(W/w),floor(L/w)*floor(W/l))
percentage~Math~Percentage Calculator~p=Percent:15,v=Of value:200~Result::p*v/100
percent-change~Math~Percentage Change Calculator~a=Old:50,b=New:65~Change %::(b-a)/abs(a)*100
quadratic~Math~Quadratic Equation Solver~a=a:1,b=b:-3,c=c:2~Root 1::(-b+sqrt(b*b-4*a*c))/(2*a) ;; Root 2::(-b-sqrt(b*b-4*a*c))/(2*a)
circle~Geometry~Circle Calculator~r=Radius:5~Area::PI*r*r ;; Circumference::2*PI*r
rectangle~Geometry~Rectangle Calculator~w=Width:4,h=Height:6~Area::w*h ;; Perimeter::2*(w+h) ;; Diagonal::hypot(w,h)
triangle~Geometry~Triangle Area by Sides~a=Side a:3,b=Side b:4,c=Side c:5~Area::sqrt((a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c))/4
trapezoid~Geometry~Trapezoid Area~a=Base a:5,b=Base b:9,h=Height:4~Area::(a+b)*h/2
ellipse~Geometry~Ellipse Area~a=Semi axis a:5,b=Semi axis b:3~Area::PI*a*b
sphere~Geometry~Sphere Volume and Surface~r=Radius:5~Volume::4/3*PI*r**3 ;; Surface::4*PI*r*r
cylinder~Geometry~Cylinder Volume and Surface~r=Radius:3,h=Height:10~Volume::PI*r*r*h ;; Surface::2*PI*r*(r+h)
cone~Geometry~Cone Volume and Surface~r=Radius:3,h=Height:4~Volume::PI*r*r*h/3 ;; Surface::PI*r*(r+hypot(r,h))
box~Geometry~Cuboid Volume and Surface~a=Length:2,b=Width:3,c=Height:4~Volume::a*b*c ;; Surface::2*(a*b+b*c+a*c)
trig~Trigonometry~Sine Cosine Tangent Calculator~d=Angle degrees:30~sin::sin(d*PI/180) ;; cos::cos(d*PI/180) ;; tan::tan(d*PI/180)
arctrig~Trigonometry~Inverse Trig Calculator~x=Ratio:0.5~asin deg::asin(x)*180/PI ;; acos deg::acos(x)*180/PI ;; atan deg::atan(x)*180/PI
right-triangle~Trigonometry~Right Triangle Solver~a=Leg a:3,b=Leg b:4~Hypotenuse::hypot(a,b) ;; Angle A deg::atan(a/b)*180/PI
law-cosines~Trigonometry~Law of Cosines Solver~a=Side a:5,b=Side b:7,C=Angle C degrees:60~Side c::sqrt(a*a+b*b-2*a*b*cos(C*PI/180))
ohms-law~Science~Ohms Law Calculator~V=Volts:12,R=Ohms:6~Amps::V/R ;; Watts::V*V/R
kinetic-energy~Science~Kinetic Energy Calculator~m=Mass kg:10,v=Velocity m/s:5~Joules::m*v*v/2
bmi~Science~BMI Calculator~w=Weight kg:70,h=Height cm:175~BMI::w/pow(h/100,2)
free-fall~Science~Free Fall Time and Velocity~h=Drop height meters:20~Fall time s::sqrt(2*h/9.80665) ;; Impact velocity m/s::sqrt(2*h*9.80665)
projectile-range~Science~Projectile Motion Calculator~v=Launch velocity m/s:30,a=Launch angle degrees:45~Range meters::v*v*sin(2*a*PI/180)/9.80665 ;; Max height meters::v*v*pow(sin(a*PI/180),2)/(2*9.80665)
mortgage~Finance~Mortgage Payment Calculator~P=Loan amount:300000,r=Annual rate %:6.5,n=Term years:30~Monthly payment::r/1200*P*pow(1+r/1200,n*12)/(pow(1+r/1200,n*12)-1) ;; Total paid::r/1200*P*pow(1+r/1200,n*12)/(pow(1+r/1200,n*12)-1)*n*12
retirement-fv~Finance~Retirement Savings Future Value~P=Current savings:20000,m=Monthly contribution:500,r=Annual return %:7,y=Years:25~Future value::P*pow(1+r/100,y)+m*12*((pow(1+r/100,y)-1)/(r/100))
tip-split~Finance~Tip and Bill Split Calculator~b=Bill amount:100,t=Tip %:18,p=People:4~Tip::b*t/100 ;; Total::b*(1+t/100) ;; Per person::b*(1+t/100)/p
bmr-men~Health~BMR Calculator for Men~w=Weight kg:75,h=Height cm:175,a=Age years:30~BMR::10*w+6.25*h-5*a+5
bmr-women~Health~BMR Calculator for Women~w=Weight kg:60,h=Height cm:165,a=Age years:28~BMR::10*w+6.25*h-5*a-161
calorie-needs~Health~Daily Calorie Needs (TDEE) Calculator~b=BMR:1500,f=Activity factor 1.2-1.9:1.55~Calories per day::b*f
water-intake~Health~Daily Water Intake Calculator~w=Weight kg:70~Liters per day::w*0.033
target-hr~Health~Target Heart Rate Zone Calculator~a=Age years:30,rhr=Resting heart rate:65~Max heart rate::220-a ;; Fat burn low bpm::(220-a-rhr)*0.5+rhr ;; Fat burn high bpm::(220-a-rhr)*0.7+rhr ;; Cardio low bpm::(220-a-rhr)*0.7+rhr ;; Cardio high bpm::(220-a-rhr)*0.85+rhr
z-score~Statistics~Z Score Calculator~x=Value:85,m=Mean:75,s=Std dev:10~Z score::(x-m)/s
confidence-interval~Statistics~95% Confidence Interval Calculator~m=Sample mean:50,s=Std dev:5,n=Sample size:30~Margin of error::1.96*s/sqrt(n) ;; Lower bound::m-1.96*s/sqrt(n) ;; Upper bound::m+1.96*s/sqrt(n)
concrete-volume~Business~Concrete Volume Calculator~l=Length meters:5,w=Width meters:3,d=Depth meters:0.15~Volume m3::l*w*d ;; 25kg bags needed::ceil(l*w*d/0.0125)
paint-coverage~Business~Paint Coverage Calculator~a=Wall area m2:50,c=Coverage per liter m2:10,n=Coats:2~Liters needed::a*n/c
"""

# slug ~ category ~ title ~ default input ~ js expression over s (list a = numbers)
TEXTS = r"""
mean~Statistics~Mean Calculator~2 4 4 5 9~a.reduce((x,y)=>x+y,0)/a.length
median~Statistics~Median Calculator~2 4 4 5 9~((b)=>(b[(b.length-1)>>1]+b[b.length>>1])/2)([...a].sort((x,y)=>x-y))
mode~Statistics~Mode Calculator~2 4 4 5 9~((c)=>{a.forEach(x=>c.set(x,(c.get(x)||0)+1));const m=Math.max(...c.values());return [...c].filter(e=>e[1]===m).map(e=>e[0]).join(', ')})(new Map())
variance~Statistics~Variance Calculator~2 4 4 5 9~((m)=>a.reduce((x,y)=>x+(y-m)**2,0)/a.length)(a.reduce((x,y)=>x+y,0)/a.length)
std-dev~Statistics~Standard Deviation Calculator~2 4 4 5 9~((m)=>Math.sqrt(a.reduce((x,y)=>x+(y-m)**2,0)/(a.length-1)))(a.reduce((x,y)=>x+y,0)/a.length)
sum~Statistics~Sum Calculator~2 4 4 5 9~a.reduce((x,y)=>x+y,0)
range~Statistics~Range Calculator~2 4 4 5 9~Math.max(...a)-Math.min(...a)
gcd-lcm~Math~GCD and LCM Calculator~48, 180~((g)=>{const gg=a.reduce(g);const ll=a.reduce((x,y)=>x*y/g(x,y));return 'GCD: '+gg+'\nLCM: '+ll})(function g(x,y){return y?g(y,x%y):x})
prime-check~Math~Prime Number Checker~97~((n)=>{if(n<2)return 'Not prime';for(let i=2;i*i<=n;i++)if(n%i===0)return 'Not prime (divisible by '+i+')';return 'Prime'})(a[0])
factorial~Math~Factorial Calculator~10~((n)=>{let f=1n;for(let i=2n;i<=BigInt(n);i++)f*=i;return f.toString()})(a[0])
fibonacci-nth~Math~Nth Fibonacci Number Calculator~20~((n)=>{let x=0n,y=1n;for(let i=0;i<n;i++){const t=x+y;x=y;y=t}return x.toString()})(a[0])
ncr~Statistics~Combinations (nCr) Calculator~10, 3~((n,r)=>{const f=k=>{let p=1n;for(let i=2n;i<=BigInt(k);i++)p*=i;return p};return (f(n)/(f(r)*f(n-r))).toString()})(a[0],a[1])
npr~Statistics~Permutations (nPr) Calculator~10, 3~((n,r)=>{const f=k=>{let p=1n;for(let i=2n;i<=BigInt(k);i++)p*=i;return p};return (f(n)/f(n-r)).toString()})(a[0],a[1])
percentile~Statistics~Percentile Rank Calculator~55, 2 4 4 5 9 10 20 30 40 55 60~((v,arr)=>{const b=arr.filter(x=>x<v).length;return (b/arr.length*100).toFixed(1)+'%'})(a[0],a.slice(1))
anagram-check~Text~Anagram Checker~listen, silent~((p)=>{const norm=t=>t.toLowerCase().replace(/[^a-z0-9]/g,'').split('').sort().join('');return norm(p[0])===norm(p[1]||'')?'Anagrams':'Not anagrams'})(s.split(','))
palindrome-check~Text~Palindrome Checker~A man a plan a canal Panama~((t)=>{const c=t.toLowerCase().replace(/[^a-z0-9]/g,'');return c===[...c].reverse().join('')?'Palindrome':'Not a palindrome'})(s)
gst-bulk~Business~GST Bulk Invoice Calculator~Widget, 10, 99.50, 18\nBolt, 200, 2, 5~((r)=>{let n=0,g=0;const o=r.map(x=>{const[i,q,p,t]=x.split(',').map(v=>v.trim());const v=q*p,y=v*t/100;n+=v;g+=y;return i+' | net '+v.toFixed(2)+' | GST '+y.toFixed(2)+' | total '+(v+y).toFixed(2)});return o.concat('NET '+n.toFixed(2),'GST '+g.toFixed(2),'GROSS '+(n+g).toFixed(2)).join('\n')})(s.split('\n').filter(x=>x.trim()))
upper~Text~Uppercase Converter~Hello world~s.toUpperCase()
lower~Text~Lowercase Converter~Hello World~s.toLowerCase()
title-case~Text~Title Case Converter~hello world~s.toLowerCase().replace(/(^|\s)\S/g,c=>c.toUpperCase())
camel-case~Text~Camel Case Converter~hello world example~s.toLowerCase().trim().replace(/[^a-z0-9]+(.)/g,(m,c)=>c.toUpperCase())
snake-case~Text~Snake Case Converter~Hello World Example~s.trim().toLowerCase().replace(/[^a-z0-9]+/g,'_')
reverse~Text~Reverse Text~Hello world~[...s].reverse().join('')
word-count~Text~Word and Character Counter~The quick brown fox.~'Words: '+(s.match(/\S+/g)||[]).length+'\nCharacters: '+[...s].length+'\nLines: '+s.split('\n').length
sort-lines~Text~Sort Lines~pear\napple\nmango~s.split('\n').sort((x,y)=>x.localeCompare(y)).join('\n')
dedupe-lines~Text~Remove Duplicate Lines~a\nb\na~[...new Set(s.split('\n'))].join('\n')
trim-spaces~Text~Remove Extra Spaces~too    many    spaces~s.replace(/[ \t]+/g,' ').trim()
slug~SEO~URL Slug Generator~My First Blog Post!~s.normalize('NFKD').replace(/[\u0300-\u036f]/g,'').toLowerCase().replace(/[^a-z0-9]+/g,'-').replace(/^-|-$/g,'')
meta-length~SEO~Title and Meta Length Checker~Your page title~'Characters: '+s.length+(s.length>160?' (over meta limit)':s.length>60?' (over title limit)':' (fits title)')
keyword-density~SEO~Keyword Density Analyzer~tools for tools and more tools~((w)=>{const c={};w.forEach(x=>c[x]=(c[x]||0)+1);return Object.entries(c).sort((x,y)=>y[1]-x[1]).slice(0,20).map(e=>e[0]+': '+e[1]+' ('+(e[1]*100/w.length).toFixed(1)+'%)').join('\n')})(s.toLowerCase().match(/[\p{L}\p{N}']+/gu)||[])
robots-txt~SEO~Robots TXT Generator~https://example.com~'User-agent: *\nAllow: /\nSitemap: '+s.replace(/\/$/,'')+'/sitemap.xml'
json-format~Developer~JSON Formatter~{"a":[1,2]}~JSON.stringify(JSON.parse(s),null,2)
json-minify~Developer~JSON Minifier~{ "a": [1, 2] }~JSON.stringify(JSON.parse(s))
base64-encode~Developer~Base64 Encoder~hello~btoa(String.fromCharCode(...new TextEncoder().encode(s)))
base64-decode~Developer~Base64 Decoder~aGVsbG8=~new TextDecoder().decode(Uint8Array.from(atob(s.trim()),c=>c.charCodeAt(0)))
url-encode~Developer~URL Encoder~a b&c=d~encodeURIComponent(s)
url-decode~Developer~URL Decoder~a%20b~decodeURIComponent(s)
hex-encode~Developer~Text to Hex~hello~[...new TextEncoder().encode(s)].map(b=>b.toString(16).padStart(2,'0')).join(' ')
hex-decode~Developer~Hex to Text~68 65 6c 6c 6f~new TextDecoder().decode(Uint8Array.from(s.replace(/\s/g,'').match(/../g)||[],h=>parseInt(h,16)))
html-encode~Developer~HTML Entity Encoder~<a href="x">~s.replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';')
html-decode~Developer~HTML Entity Decoder~&lt;b&gt;~new DOMParser().parseFromString(s,'text/html').documentElement.textContent
jwt-decode~Security~JWT Payload Decoder~eyJhbGciOiJub25lIn0.eyJzdWIiOiIxIn0.~JSON.stringify(JSON.parse(atob(s.split('.')[1].replace(/-/g,'+').replace(/_/g,'/'))),null,2)
sha256~Security~SHA-256 Hash Generator~hello~crypto.subtle.digest('SHA-256',new TextEncoder().encode(s)).then(b=>[...new Uint8Array(b)].map(x=>x.toString(16).padStart(2,'0')).join(''))
sha512~Security~SHA-512 Hash Generator~hello~crypto.subtle.digest('SHA-512',new TextEncoder().encode(s)).then(b=>[...new Uint8Array(b)].map(x=>x.toString(16).padStart(2,'0')).join(''))
uuid~Security~UUID Generator~5~Array.from({length:Math.min(+s||1,100)},()=>crypto.randomUUID()).join('\n')
timestamp~Developer~Unix Timestamp Converter~1700000000~new Date(+s*1000).toISOString()
"""

CHARSETS = {
    "strong": ("Strong Password Generator", "ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz23456789!@#$%^&*-_=+"),
    "alphanumeric": ("Alphanumeric Password Generator", "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"),
    "pin": ("Numeric PIN Generator", "0123456789"),
    "hex-key": ("Hex Key Generator", "0123456789abcdef"),
}


def catalog() -> list[Tool]:
    out: list[Tool] = []

    def add(slug, title, cat, kind, **params):
        out.append(Tool(slug, title, cat, kind, params))

    def nice(name):
        return name.replace("-", " ").title()

    tables = {d: {n: (f, 0, 0) for n, f in u.items()} for d, u in DOMAINS.items()}
    tables.update(SPECIAL)
    for domain, units in tables.items():
        key = domain.lower().replace(" ", "-")
        for a, b in permutations(units, 2):
            add(f"{key}-{a}-to-{b}", f"{nice(a)} to {nice(b)}", domain, "unit", a=units[a], b=units[b])
    for a, b in permutations(range(2, 37), 2):
        add(f"base-{a}-to-base-{b}", f"Base {a} to Base {b} Converter", "Number Base", "base", a=a, b=b)
    for a, b in permutations(ZONES, 2):
        x, y = (z.rsplit("/", 1)[1].replace("_", " ") for z in (a, b))
        add("time-" + f"{x}-to-{y}".lower().replace(" ", "-"), f"{x} to {y} Time Converter", "Timezones",
            "tz", a=a, b=b)
    for line in CALCS.strip().splitlines():
        slug, cat, title, ins, outs = line.split("~")
        inputs = [re.match(r"(\w+)=(.*):(.*)", i).groups() for i in ins.split(",")]
        add(slug, title, cat, "calc", i=inputs, o=[o.split("::", 1) for o in outs.split(" ;; ")])
    for line in TEXTS.strip().splitlines():
        slug, cat, title, default, expr = line.split("~", 4)
        add(slug, title, cat, "text", d=default.replace("\\n", "\n"), f=expr)
    for n in range(1, 26):
        add(f"caesar-shift-{n}", "ROT13 Encoder" if n == 13 else f"Caesar Cipher Shift {n}", "Security",
            "caesar", n=n)
    for key, (title, chars) in CHARSETS.items():
        add(f"password-{key}", title, "Security", "password", c=chars)
    add("ipv4-cidr", "IPv4 CIDR Subnet Calculator", "Networking", "cidr")
    add("chmod", "Chmod Permission Calculator", "Developer", "chmod")
    return out


# ------------------------------------------------------------------ shared web assets
APP_JS = r""""use strict";
(() => {
const T = window.T, box = document.getElementById('app');
const el = (tag, props, parent = box) => parent.appendChild(Object.assign(document.createElement(tag), props));
const field = (label, value, tag = 'input') => {
  const l = el('label', {textContent: label});
  return el(tag, {value}, l);
};
const num = v => Number.isFinite(v) ? String(Number(v.toPrecision(12))) : (typeof v === 'string' ? v : 'Check inputs');
const output = () => el('pre', {className: 'out'});
const live = (inputs, run) => {
  const out = output();
  const go = async () => {
    try { out.textContent = await run(); } catch (e) { out.textContent = 'Error: ' + e.message; }
  };
  inputs.forEach(i => i.addEventListener('input', go));
  go();
};
const kinds = {
  unit(p) {
    const x = field('Value', '1'), swap = el('button', {textContent: 'Swap direction', type: 'button'});
    let a = p.a, b = p.b, flipped = false;
    swap.onclick = () => { [a, b] = [b, a]; flipped = !flipped; x.dispatchEvent(new Event('input')); };
    live([x], () => {
      const v = parseFloat(x.value);
      const base = a[2] ? a[0] / v : a[0] * v + a[1];
      const r = b[2] ? b[0] / base : (base - b[1]) / b[0];
      return num(r) + (flipped ? ' (reversed)' : '');
    });
  },
  base(p) {
    const x = field('Base ' + p.a + ' integer', '101');
    live([x], () => {
      let s = x.value.trim().toLowerCase(), neg = s[0] === '-', n = 0n;
      if (neg) s = s.slice(1);
      if (!s) return '';
      for (const c of s) {
        const d = parseInt(c, 36);
        if (!(d < p.a)) throw new Error('invalid digit ' + c);
        n = n * BigInt(p.a) + BigInt(d);
      }
      return (neg ? '-' : '') + n.toString(p.b).toUpperCase();
    });
  },
  tz(p) {
    const parts = (zone, t) => Object.fromEntries(new Intl.DateTimeFormat('en-US', {timeZone: zone, hourCycle: 'h23',
      year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit'})
      .formatToParts(t).map(x => [x.type, x.value]));
    const wall = (zone, t) => { const q = parts(zone, t); return Date.UTC(q.year, q.month - 1, q.day, q.hour, q.minute); };
    const x = field('Date and time in ' + p.a, '');
    x.type = 'datetime-local';
    const now = parts(p.a, Date.now());
    x.value = now.year + '-' + now.month + '-' + now.day + 'T' + now.hour + ':' + now.minute;
    live([x], () => {
      const w = Date.parse(x.value + 'Z');
      let t = w - (wall(p.a, w) - w);
      t = w - (wall(p.a, t) - t);
      return p.b + '\n' + new Intl.DateTimeFormat(undefined, {timeZone: p.b, dateStyle: 'full', timeStyle: 'short'}).format(t);
    });
  },
  calc(p) {
    const names = p.i.map(i => i[0]);
    const inputs = p.i.map(i => field(i[1], i[2]));
    const math = Object.getOwnPropertyNames(Math).filter(k => !names.includes(k));
    const fns = p.o.map(o => new Function(...names, 'const {' + math + '}=Math;return (' + o[1] + ')'));
    live(inputs, () => {
      const v = inputs.map(i => parseFloat(i.value));
      return p.o.map((o, k) => o[0] + ': ' + num(fns[k](...v))).join('\n');
    });
  },
  text(p) {
    const x = field('Input', p.d, 'textarea');
    const fn = new Function('s', 'a', 'return (' + p.f + ')');
    live([x], async () => num(await fn(x.value, (x.value.match(/-?\d*\.?\d+(e-?\d+)?/gi) || []).map(Number))));
  },
  caesar(p) {
    const x = field('Text', 'Hello world', 'textarea');
    const mode = el('select', {});
    ['Encode', 'Decode'].forEach(m => el('option', {textContent: m}, mode));
    live([x, mode], () => {
      const n = mode.value === 'Encode' ? p.n : 26 - p.n;
      return x.value.replace(/[a-z]/gi, c => {
        const b = c <= 'Z' ? 65 : 97;
        return String.fromCharCode((c.charCodeAt(0) - b + n) % 26 + b);
      });
    });
  },
  password(p) {
    const len = field('Length', '16'), btn = el('button', {textContent: 'Generate', type: 'button'});
    const out = output();
    const go = () => {
      const n = Math.max(4, Math.min(256, parseInt(len.value, 10) || 16));
      const limit = 4294967296 - (4294967296 % p.c.length), a = new Uint32Array(1);
      let s = '';
      while (s.length < n) { crypto.getRandomValues(a); if (a[0] < limit) s += p.c[a[0] % p.c.length]; }
      out.textContent = s;
    };
    btn.onclick = go;
    go();
  },
  cidr() {
    const x = field('IPv4 address / prefix', '192.168.1.10/24');
    const ip = n => [24, 16, 8, 0].map(s => (n >>> s) & 255).join('.');
    live([x], () => {
      const m = x.value.trim().match(/^(\d+)\.(\d+)\.(\d+)\.(\d+)\/(\d+)$/);
      if (!m || m.slice(1, 5).some(o => o > 255) || m[5] > 32) throw new Error('use a.b.c.d/0-32');
      const bits = +m[5], addr = m.slice(1, 5).reduce((n, o) => n * 256 + +o, 0) >>> 0;
      const mask = bits ? (0xffffffff << (32 - bits)) >>> 0 : 0;
      const net = (addr & mask) >>> 0, last = (net | ~mask) >>> 0, size = 2 ** (32 - bits);
      return 'Network: ' + ip(net) + '\nMask: ' + ip(mask) + '\nBroadcast: ' + ip(last) +
        '\nFirst host: ' + ip(bits > 30 ? net : net + 1) + '\nLast host: ' + ip(bits > 30 ? last : last - 1) +
        '\nUsable hosts: ' + (bits > 30 ? size : size - 2);
    });
  },
  chmod() {
    const x = field('Octal mode', '755');
    live([x], () => {
      if (!/^[0-7]{3}$/.test(x.value)) throw new Error('enter three octal digits');
      const sym = [...x.value].map(d => (d & 4 ? 'r' : '-') + (d & 2 ? 'w' : '-') + (d & 1 ? 'x' : '-')).join('');
      return sym + '\nchmod ' + x.value + ' file';
    });
  }
};
kinds[T.k](T.p);
})();
"""

STYLE = """:root{color-scheme:light dark;--bg:#eef1f4;--fg:#14213d;--card:#fff;--ac:#0b6e4f}
@media (prefers-color-scheme:dark){:root{--bg:#101820;--fg:#e8eef2;--card:#1a2530;--ac:#5fd3a8}}
*{box-sizing:border-box}body{margin:0 auto;max-width:760px;padding:1rem;background:var(--bg);color:var(--fg);font:16px/1.5 system-ui,sans-serif}
a{color:var(--ac)}label{display:block;margin:.75rem 0}
input,select,textarea,button,pre{font:inherit;color:inherit;background:var(--card);border:1px solid var(--fg);border-radius:4px;padding:.55rem;max-width:100%}
input,textarea{display:block;width:100%}textarea{min-height:9rem}button{cursor:pointer}button:disabled{opacity:.4;cursor:default}
pre.out{white-space:pre-wrap;overflow-wrap:anywhere;border-left:6px solid var(--ac);font-weight:600}
ul{list-style:none;padding:0}li{background:var(--card);margin:.35rem 0;padding:.6rem .8rem;border-radius:4px}li small{display:block;opacity:.7}
.bar{display:flex;gap:.5rem;flex-wrap:wrap}.bar input{flex:2 1 14rem;width:auto}.bar select{flex:1 1 9rem}
"""

INDEX = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Swarm Tools</title>
<link rel="stylesheet" href="style.css">
</head>
<body>
<h1>Swarm Tools</h1>
<div class="bar">
<input id="q" type="search" placeholder="Search tools, e.g. mile to kilometer" aria-label="Search">
<select id="c" aria-label="Category"><option value="">All categories</option></select>
</div>
<p id="n" aria-live="polite"></p>
<ul id="l"></ul>
<div class="bar"><button id="p" type="button">Previous</button><button id="x" type="button">Next</button></div>
<script src="catalog.js"></script>
<script>
(() => {
const {cats, tools} = window.CATALOG, $ = i => document.getElementById(i), SIZE = 50;
const text = tools.map(t => (t[1] + ' ' + cats[t[2]]).toLowerCase());
let page = 0, hits = tools, timer;
cats.forEach((c, i) => $('c').add(new Option(c, i)));
function draw() {
  const pages = Math.max(1, Math.ceil(hits.length / SIZE));
  page = Math.min(page, pages - 1);
  $('l').replaceChildren(...hits.slice(page * SIZE, (page + 1) * SIZE).map(t => {
    const li = document.createElement('li'), a = document.createElement('a'), s = document.createElement('small');
    a.href = 'tools/' + t[0] + '.html';
    a.textContent = t[1];
    s.textContent = cats[t[2]];
    li.append(a, s);
    return li;
  }));
  $('n').textContent = hits.length ? hits.length.toLocaleString() + ' tools, page ' + (page + 1) + ' of ' + pages
    : 'No tools match. Try fewer words or another category.';
  $('p').disabled = page === 0;
  $('x').disabled = page >= pages - 1;
}
function filter() {
  const words = $('q').value.toLowerCase().split(/\\s+/).filter(Boolean), c = $('c').value;
  hits = tools.filter((t, i) => (c === '' || t[2] === +c) && words.every(w => text[i].includes(w)));
  page = 0;
  draw();
}
$('q').oninput = () => { clearTimeout(timer); timer = setTimeout(filter, 120); };
$('c').onchange = filter;
$('p').onclick = () => { page--; draw(); };
$('x').onclick = () => { page++; draw(); };
draw();
})();
</script>
</body>
</html>
"""


def render(t: Tool) -> str:
    data = json.dumps({"k": t.kind, "p": t.params}, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    title = htmllib.escape(t.title)
    return ('<!DOCTYPE html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n'
            '<meta name="viewport" content="width=device-width,initial-scale=1">\n'
            f'<title>{title}</title>\n<meta name="description" content="{title}. Free, runs in your browser.">\n'
            '<link rel="stylesheet" href="../style.css">\n</head>\n<body>\n<p><a href="../index.html">All tools</a></p>\n'
            f'<h1>{title}</h1>\n<div id="app"></div>\n<script>window.T={data};</script>\n'
            '<script src="../app.js"></script>\n</body>\n</html>\n')


def write_atomic(path: Path, text: str) -> int:
    data = text.encode("utf-8")
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_bytes(data)
    os.replace(tmp, path)
    return len(data)


def build_one(tool: Tool) -> tuple[str, int, bool]:
    """Returns (status, bytes added, is_new)."""
    path = TOOLS / (tool.slug + ".html")
    try:
        page = render(tool)
        old = path.read_bytes() if path.exists() else None
        if old == page.encode("utf-8"):
            return "same", 0, False
        return "wrote", write_atomic(path, page) - len(old or b""), old is None
    except (OSError, ValueError, TypeError) as exc:
        log(f"failed {tool.slug}: {exc!r}")
        return "failed", 0, False


def write_index(tools: list[Tool], champions: dict) -> None:
    have = set(os.listdir(TOOLS))
    rows = [(t.slug, t.title, t.cat) for t in tools if t.slug + ".html" in have]
    known = {t.slug for t in tools}
    rows += [(s, c.get("title", s), "Evolved Classics") for s, c in sorted(champions.items())
             if s not in known and s + ".html" in have]
    cats = sorted({r[2] for r in rows})
    where = {c: i for i, c in enumerate(cats)}
    data = {"cats": cats, "tools": [[s, n, where[c]] for s, n, c in rows]}
    write_atomic(DOCS / "catalog.js",
                 "window.CATALOG=" + json.dumps(data, ensure_ascii=False, separators=(",", ":")) + ";\n")
    write_atomic(DOCS / "index.html", INDEX)


def audit(tools: list[Tool]) -> None:
    if len({t.slug for t in tools}) != len(tools):
        raise SystemExit("duplicate slugs in catalog")
    if len({(t.cat, t.title, t.kind, json.dumps(t.params, sort_keys=True)) for t in tools}) != len(tools):
        raise SystemExit("duplicate tools in catalog")
    if len(tools) < 14_000:
        raise SystemExit(f"catalog too small: {len(tools)}")
    node = shutil.which("node")
    if node:
        subprocess.run([node, "--check", str(DOCS / "app.js")], check=True, timeout=30)


def build_catalog(tools: list[Tool], stop: asyncio.Event) -> None:
    have = set(os.listdir(TOOLS))
    todo = sorted(tools, key=lambda t: t.slug + ".html" in have)  # missing first
    used, failed = disk_bytes(), 0
    # No batch-size cap: every tool is submitted to the pool at once instead of being
    # chunked into sequential groups; WORKERS threads still bound actual concurrency.
    with cf.ThreadPoolExecutor(max_workers=WORKERS) as pool:
        for status, size, _ in pool.map(build_one, todo):
            used += size
            failed += status == "failed"
            if used >= CATALOG_LIMIT:
                break
    log("catalog build finished failed=%d disk=%.1fMB" % (failed, used / 1048576))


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
        for folder, _, files in os.walk(base):
            total += sum(os.path.getsize(os.path.join(folder, f)) for f in files)
    return total


# --------------------------------------------------------------------------- swarm
class Swarm:
    def __init__(self, state: dict):
        self.s = state
        self.tools: list[Tool] = []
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
        if len(fit) > 2_000_000:  # raised 100x (was 20000/10000): only trims to stop unbounded RAM growth
            keep = {e[0] for e in self.s["pool"]} | {c["seed"] for c in self.s["champions"].values()}
            top = dict(sorted(fit.items(), key=lambda kv: -kv[1])[:1_000_000])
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
        self.s["pool"] = pool  # no [:64] cap: every improved seed is kept, pool grows without a ceiling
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

    def checkpoint(self) -> None:
        self.enforce_disk()
        write_index(self.tools, self.s["champions"])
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
            # k used to scale with population alone, uncapped. Once population's own ceiling was
            # raised (to let it keep growing), k scaled right along with it - at a few million
            # population, k became hundreds of thousands of candidates for ONE generation, which
            # can never finish in reasonable time. That's exactly why population kept climbing
            # (it's a separate, fast heartbeat loop) while generation/passed/failed/promoted/tools
            # sat frozen: evolver was stuck inside one impossibly large generation. Batch size has
            # to be bounded by how many candidates can actually be evaluated in parallel (WORKERS),
            # not by population size, or a generation simply never completes.
            k = max(4, min(sw.s["population"] // 25, WORKERS * 50))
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
    (DOCS / ".nojekyll").touch()
    write_atomic(DOCS / "app.js", APP_JS)
    write_atomic(DOCS / "style.css", STYLE)
    sw = Swarm(st)
    sw.tools = catalog()
    audit(sw.tools)
    log("start run=%d population=%s champions=%d node=%s runtime=%ds" % (
        st["runs"], format(st["population"], ","), len(st["champions"]), bool(NODE), RUNTIME))
    stop = asyncio.Event()
    loop = asyncio.get_running_loop()
    for sig in (signal.SIGINT, signal.SIGTERM):
        try:
            loop.add_signal_handler(sig, stop.set)
        except (NotImplementedError, RuntimeError):
            pass
    pool = cf.ThreadPoolExecutor(max_workers=WORKERS)  # was fixed at 2: raised so generations run with full concurrency
    tasks = [asyncio.create_task(heartbeat(sw, stop)), asyncio.create_task(evolver(sw, stop, pool)),
             asyncio.create_task(checkpointer(sw, stop)),
             asyncio.create_task(asyncio.to_thread(build_catalog, sw.tools, stop))]
    try:
        await asyncio.wait_for(stop.wait(), timeout=RUNTIME)
    except asyncio.TimeoutError:
        pass
    stop.set()
    for r in await asyncio.gather(*tasks, return_exceptions=True):
        if isinstance(r, BaseException):
            log("task error: %r" % r)
    pool.shutdown(wait=True)
    sw.checkpoint()
    log("stopped population=%s generation=%d tools=%d" % (
        format(sw.s["population"], ","), sw.s["generation"], len(sw.s["champions"])))


if __name__ == "__main__":
    asyncio.run(amain())
