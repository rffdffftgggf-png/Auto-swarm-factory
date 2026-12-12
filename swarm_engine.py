#!/usr/bin/env python3
"""swarm_engine.py v2 - API-free tool catalog + self-evolving software factory (Python stdlib only).

v2 additions
  * resource governor: RAM / cgroup / disk are measured at runtime and every cap (population, fit cache,
    disk, catalog) is derived from what the machine really has. Env overrides: SWARM_RAM_FRACTION,
    SWARM_DISK_FRACTION, SWARM_CEILING_MAX, SWARM_DISK_MAX_GB.
  * 15-bit species gene (32,768 slots, uniformly mapped, real species weighted above hybrids).
  * 34 new tool families, 31 new engineering calculators + plugin system: drop any *.adv file (same format as ADV) into ./plugins/.
  * platform outputs for building apps on top: docs/sdk.js, modules/swarm_sdk.py, docs/registry.json,
    PWA manifest + service worker (offline / installable), optional sitemap (SITE_URL=https://...).
  * CLI: --doctor  --list  --run GROUP OP TEXT  --verify (py/js parity)  --once N  --serve [PORT]
"""
from __future__ import annotations

import argparse
import array
import asyncio
import base64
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
import sys
import tempfile
import textwrap
import time
import timeit
from itertools import combinations, permutations
from html.parser import HTMLParser
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent
STATE = ROOT / "state.json"
DOCS = ROOT / "docs"
TOOLS = DOCS / "tools"
MODS = ROOT / "modules"
PLUGINS = ROOT / "plugins"

TICK = 10.0
GROWTH = 1.10
START = 10
RUNTIME = int(os.environ.get("RUNTIME_SECONDS", "7200"))  # run completes, finalizes and saves automatically
CHECKPOINT_EVERY = 60
WORKERS = (os.cpu_count() or 2) * 4  # scales with however many CPUs the runner has


def _envf(name: str, default: float) -> float:
    try:
        return float(os.environ.get(name, default))
    except ValueError:
        return float(default)


CEIL_MAX = int(_envf("SWARM_CEILING_MAX", 1_000_000_000))      # hard upper bound on agents (8 bytes each)
DISK_MAX = int(_envf("SWARM_DISK_MAX_GB", 100) * 1024 ** 3)    # hard upper bound on bytes we may use
RAM_FRACTION = _envf("SWARM_RAM_FRACTION", 0.35)               # share of *available* RAM the agent array may use
DISK_FRACTION = _envf("SWARM_DISK_FRACTION", 0.60)             # share of *free* disk we may add to
# Live limits, recomputed by refresh_limits(): a fixed number is wrong on both a 2 GB laptop and a 64 GB box.
CEILING = 100_000_000
DISK_SOFT = 10_000 * 1024 * 1024
CATALOG_LIMIT = 8_000 * 1024 * 1024
FIT_MAX = 2_000_000


def _meminfo() -> dict:
    info = {}
    try:
        with open("/proc/meminfo", encoding="ascii") as fh:
            for line in fh:
                k, _, v = line.partition(":")
                info[k] = int(v.split()[0]) * 1024
    except (OSError, ValueError, IndexError):
        pass
    return info


def _cgroup() -> tuple:
    """(limit, used) of the container memory cgroup, or (0, 0)."""
    for lim, cur in (("/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory.current"),
                     ("/sys/fs/cgroup/memory/memory.limit_in_bytes", "/sys/fs/cgroup/memory/memory.usage_in_bytes")):
        try:
            v = Path(lim).read_text().strip()
            if v.isdigit() and int(v) < 1 << 60:
                return int(v), int(Path(cur).read_text().strip())
        except (OSError, ValueError):
            continue
    return 0, 0


def rss_bytes() -> int:
    try:
        for line in Path("/proc/self/status").read_text().splitlines():
            if line.startswith("VmRSS:"):
                return int(line.split()[1]) * 1024
    except (OSError, ValueError):
        pass
    return 0


def resources() -> dict:
    mi = _meminfo()
    total, avail = mi.get("MemTotal", 0), mi.get("MemAvailable", mi.get("MemFree", 0))
    lim, used = _cgroup()
    if lim and (not total or lim < total):
        total, avail = lim, max(0, min(avail or lim, lim - used))
    try:
        free = shutil.disk_usage(ROOT).free
    except OSError:
        free = 0
    return dict(ram_total=total, ram_avail=avail, disk_free=free, cpus=os.cpu_count() or 1, rss=rss_bytes())


def refresh_limits(held_ram: int = 0, held_disk: int = 0) -> dict:
    """Derive every cap from the machine. held_* = bytes we already occupy (they count toward our budget)."""
    global CEILING, DISK_SOFT, CATALOG_LIMIT, FIT_MAX
    r = resources()
    ram = r["ram_avail"] or (1 << 30)
    CEILING = max(1_000, min(CEIL_MAX, (held_ram + int(ram * RAM_FRACTION)) // 8))
    FIT_MAX = max(200_000, min(20_000_000, int(ram * 0.10) // 160))
    free = r["disk_free"] or (4 << 30)
    DISK_SOFT = max(256 << 20, min(DISK_MAX, held_disk + int(free * DISK_FRACTION)))
    CATALOG_LIMIT = int(DISK_SOFT * 0.8)
    return r


def memory_pressure() -> bool:
    r = resources()
    return bool(r["ram_total"]) and r["ram_avail"] < 0.10 * r["ram_total"]


refresh_limits()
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
    keep = 7 | (255 << 56) | (3 << 27) | (3 << 46)  # species genes come from parent a
    return ((c & ~keep) | (a & keep)) & MASK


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
        seed=seed, si=SPECIES_TABLE[((bits(seed, 0, 3) | bits(seed, 56, 8) << 3 | bits(seed, 27, 2) << 11 | bits(seed, 46, 2) << 13)
                           * len(SPECIES_TABLE)) >> 15], mask=bits(seed, 3, 12),
        dec=(2, 3, 4, 5, 6, 8, 10, 12)[bits(seed, 15, 3)],
        radius=(0, 2, 4, 6, 8, 10, 12, 16)[bits(seed, 18, 3)],
        hue=bits(seed, 21, 6) / 64.0, bgl=bits(seed, 29, 4) / 15.0, fgl=bits(seed, 33, 4) / 15.0,
        sat=(bits(seed, 37, 3) + 1) / 8.0, hue2=bits(seed, 40, 6) / 64.0,
        font=bits(seed, 48, 2), niche=bits(seed, 50, 3),
        indent=(2, 4, 3, 8, 1, 6, 2, 4)[bits(seed, 53, 3)],
    )


def palette(p: dict):
    bg = hsl_hex(p["hue"], p["sat"] * 0.5, p["bgl"])
    fg = hsl_hex(p["hue"], p["sat"] * 0.4, p["fgl"])
    if wcag(bg, fg) < 4.5:  # repair instead of discarding: keeps far more genomes viable
        fg = max((hsl_hex(p["hue"], p["sat"] * 0.4, l) for l in (0.04, 0.96)), key=lambda c: wcag(bg, c))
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


# --------------------------------------------------------------------------- advanced species (data driven)
# "@species" then one op per line: name ~ python ~ javascript ~ sample input ~ expected output
# s = raw text, a = numbers, w = words, L = lines
ADV = r"""
@statistics
mean~sum(a)/len(a)~sum(a)/a.length~2 4 9~5
median~(sorted(a)[(len(a)-1)//2]+sorted(a)[len(a)//2])/2~(srt(a)[(a.length-1)>>1]+srt(a)[a.length>>1])/2~9 1 4 2~3
variance~sum((x-sum(a)/len(a))**2 for x in a)/len(a)~sum(a.map(x=>(x-sum(a)/a.length)**2))/a.length~2 4 6 8~5
geomean~math.prod(a)**(1/len(a))~Math.pow(a.reduce((p,x)=>p*x,1),1/a.length)~2 8~4
harmonic~len(a)/sum(1/x for x in a)~a.length/sum(a.map(x=>1/x))~2 6 3~3
@number_theory
gcd~math.gcd(int(a[0]),int(a[1]))~gcd(a[0],a[1])~48 18~6
lcm~int(a[0])*int(a[1])//math.gcd(int(a[0]),int(a[1]))~a[0]*a[1]/gcd(a[0],a[1])~4 6~12
primes~' '.join(str(i) for i in range(2,min(int(a[0]),10000)+1) if all(i%d for d in range(2,math.isqrt(i)+1)))~rng(2,Math.min(a[0],10000)).filter(isPrime).join(' ')~20~2 3 5 7 11 13 17 19
divisors~' '.join(str(i) for i in range(1,min(int(a[0]),100000)+1) if int(a[0])%i==0)~rng(1,Math.min(a[0],100000)).filter(i=>a[0]%i===0).join(' ')~28~1 2 4 7 14 28
totient~sum(1 for i in range(1,min(int(a[0]),100000)+1) if math.gcd(i,int(a[0]))==1)~rng(1,Math.min(a[0],100000)).filter(i=>gcd(i,a[0])===1).length~36~12
@matrix
transpose~'\n'.join(' '.join(r) for r in zip(*[l.split() for l in L]))~L[0].trim().split(/\s+/).map((_,i)=>L.map(l=>l.trim().split(/\s+/)[i]).join(' ')).join('\n')~1 2\n3 4~1 3\n2 4
trace~sum(float(l.split()[i]) for i,l in enumerate(L))~sum(L.map((l,i)=>+l.trim().split(/\s+/)[i]))~1 2\n3 4~5
det2~a[0]*a[3]-a[1]*a[2]~a[0]*a[3]-a[1]*a[2]~1 2\n3 4~-2
rowsums~' '.join(n(sum(map(float,l.split()))) for l in L)~L.map(l=>n(sum(l.trim().split(/\s+/).map(Number)))).join(' ')~1 2\n3 4~3 7
@vector
magnitude~math.sqrt(sum(x*x for x in a))~Math.sqrt(sum(a.map(x=>x*x)))~3 4~5
dot~sum(x*y for x,y in zip(a[:len(a)//2],a[len(a)//2:]))~sum(a.slice(0,a.length>>1).map((x,i)=>x*a[(a.length>>1)+i]))~1 2 3 4 5 6~32
distance~math.sqrt(sum((x-y)**2 for x,y in zip(a[:len(a)//2],a[len(a)//2:])))~Math.sqrt(sum(a.slice(0,a.length>>1).map((x,i)=>(x-a[(a.length>>1)+i])**2)))~0 0 3 4~5
manhattan~sum(abs(x-y) for x,y in zip(a[:len(a)//2],a[len(a)//2:]))~sum(a.slice(0,a.length>>1).map((x,i)=>Math.abs(x-a[(a.length>>1)+i])))~0 0 3 4~7
@roman_numeral
to_roman~roman(int(a[0]))~roman(a[0])~2026~MMXXVI
from_roman~unroman(s)~unroman(s)~XIV~14
add_roman~roman(unroman(w[0])+unroman(w[1]))~roman(unroman(w[0])+unroman(w[1]))~X V~XV
year_check~'valid' if roman(unroman(s))==s.strip().upper() else 'invalid'~roman(unroman(s))===s.trim().toUpperCase()?'valid':'invalid'~IIII~invalid
@bitwise
and_~int(a[0])&int(a[1])~a[0]&a[1]~12 10~8
or_~int(a[0])|int(a[1])~a[0]|a[1]~12 10~14
xor~int(a[0])^int(a[1])~a[0]^a[1]~12 10~6
popcount~bin(int(a[0])).count('1')~(a[0]>>>0).toString(2).split('1').length-1~255~8
gray~int(a[0])^(int(a[0])>>1)~a[0]^(a[0]>>1)~10~15
@radix
binary~format(int(a[0]),'b')~a[0].toString(2)~10~1010
octal~format(int(a[0]),'o')~a[0].toString(8)~64~100
hexa~format(int(a[0]),'X')~a[0].toString(16).toUpperCase()~255~FF
from_binary~int(s.strip(),2)~parseInt(s.trim(),2)~1111~15
@sequence
fibonacci~' '.join(map(str,fib(min(int(a[0]),70))))~fib(Math.min(a[0],70)).join(' ')~7~0 1 1 2 3 5 8
squares~' '.join(str(i*i) for i in range(1,min(int(a[0]),1000)+1))~rng(1,Math.min(a[0],1000)).map(i=>i*i).join(' ')~4~1 4 9 16
triangular~' '.join(str(i*(i+1)//2) for i in range(1,min(int(a[0]),1000)+1))~rng(1,Math.min(a[0],1000)).map(i=>i*(i+1)/2).join(' ')~4~1 3 6 10
collatz~' '.join(map(str,collatz(int(a[0]))))~collatz(a[0]).join(' ')~6~6 3 10 5 16 8 4 2 1
@finance_lab
emi~a[0]*(a[1]/1200)/(1-(1+a[1]/1200)**-a[2])~a[0]*(a[1]/1200)/(1-Math.pow(1+a[1]/1200,-a[2]))~1200 12 1~1212
compound~a[0]*(1+a[1]/100)**a[2]~a[0]*Math.pow(1+a[1]/100,a[2])~1000 10 2~1210
cagr~((a[1]/a[0])**(1/a[2])-1)*100~(Math.pow(a[1]/a[0],1/a[2])-1)*100~100 121 2~10
npv~sum(v/(1+a[0]/100)**i for i,v in enumerate(a[1:]))~sum(a.slice(1).map((v,i)=>v/Math.pow(1+a[0]/100,i)))~10 -100 110~0
@geometry_lab
polygon_area~abs(sum(a[i]*a[(i+3)%len(a)]-a[(i+2)%len(a)]*a[i+1] for i in range(0,len(a),2)))/2~Math.abs(sum(rng(0,a.length/2-1).map(k=>a[2*k]*a[(2*k+3)%a.length]-a[(2*k+2)%a.length]*a[2*k+1])))/2~0 0 4 0 4 3~6
heron~math.sqrt((a[0]+a[1]+a[2])*(-a[0]+a[1]+a[2])*(a[0]-a[1]+a[2])*(a[0]+a[1]-a[2]))/4~Math.sqrt((a[0]+a[1]+a[2])*(-a[0]+a[1]+a[2])*(a[0]-a[1]+a[2])*(a[0]+a[1]-a[2]))/4~3 4 5~6
midpoint~n((a[0]+a[2])/2)+' '+n((a[1]+a[3])/2)~n((a[0]+a[2])/2)+' '+n((a[1]+a[3])/2)~0 0 4 6~2 3
slope~(a[3]-a[1])/(a[2]-a[0])~(a[3]-a[1])/(a[2]-a[0])~1 1 3 5~2
@cipher
atbash~''.join(chr(155-ord(c)) if 'A'<=c<='Z' else chr(219-ord(c)) if 'a'<=c<='z' else c for c in s)~s.replace(/[A-Za-z]/g,c=>String.fromCharCode((c<='Z'?155:219)-c.charCodeAt(0)))~Abc~Zyx
caesar3~shift(s,3)~shift(s,3)~xyz~abc
uncaesar3~shift(s,23)~shift(s,23)~abc~xyz
rot47~''.join(chr(33+(ord(c)-33+47)%94) if 33<=ord(c)<=126 else c for c in s)~s.replace(/[!-\x7e]/g,c=>String.fromCharCode(33+(c.charCodeAt(0)-33+47)%94))~Hello~w6==@
@morse
encode~' '.join(MORSE[c] for c in s.upper() if c in MORSE)~[...s.toUpperCase()].filter(c=>MORSE[c]).map(c=>MORSE[c]).join(' ')~SOS~... --- ...
decode~''.join(UNMORSE.get(x,'?') for x in w)~w.map(x=>UNMORSE[x]||'?').join('')~... --- ...~SOS
dots~s.count('.')~s.split('.').length-1~... ---~3
nato~' '.join(NATO[ord(c)-65] for c in s.upper() if 'A'<=c<='Z')~[...s.toUpperCase()].filter(c=>c>='A'&&c<='Z').map(c=>NATO[c.charCodeAt(0)-65]).join(' ')~ab~Alfa Bravo
@checksum
luhn~'valid' if luhn(s) else 'invalid'~luhn(s)?'valid':'invalid'~79927398713~valid
isbn13~'valid' if len(d(s))==13 and sum(x*(3 if i%2 else 1) for i,x in enumerate(d(s)))%10==0 else 'invalid'~d(s).length===13&&sum(d(s).map((x,i)=>x*(i%2?3:1)))%10===0?'valid':'invalid'~9780306406157~valid
digit_sum~sum(d(s))~sum(d(s))~9875~29
digital_root~1+(int(a[0])-1)%9 if a[0] else 0~a[0]?1+(a[0]-1)%9:0~9875~2
@text_analytics
vowels~sum(c in 'aeiou' for c in s.lower())~[...s.toLowerCase()].filter(c=>'aeiou'.includes(c)).length~Hello World~3
longest~max(w,key=len)~w.reduce((p,x)=>x.length>p.length?x:p,'')~a bbb cc~bbb
unique~len(set(s.lower().split()))~new Set(w.map(x=>x.toLowerCase())).size~A a b~2
frequent~max(w,key=w.count)~w.reduce((p,x)=>cnt(w,x)>cnt(w,p)?x:p,w[0])~x y y z~y
reading_secs~math.ceil(len(w)/200*60)~Math.ceil(w.length/200*60)~one two three four five~2
@case_lab
camel~''.join(x.lower() if i==0 else x.capitalize() for i,x in enumerate(w))~w.map((x,i)=>i?cap(x):x.toLowerCase()).join('')~hello big world~helloBigWorld
pascal~''.join(x.capitalize() for x in w)~w.map(cap).join('')~hello world~HelloWorld
snake~'_'.join(w).lower()~w.join('_').toLowerCase()~Hello World~hello_world
kebab~'-'.join(w).lower()~w.join('-').toLowerCase()~Hello World~hello-world
swapcase~s.swapcase()~[...s].map(c=>c===c.toUpperCase()?c.toLowerCase():c.toUpperCase()).join('')~aBc~AbC
@line_lab
number~'\n'.join('%d. %s'%(i+1,x) for i,x in enumerate(L))~L.map((x,i)=>(i+1)+'. '+x).join('\n')~a\nb~1. a\n2. b
nonempty~'\n'.join(x for x in L if x.strip())~L.filter(x=>x.trim()).join('\n')~a\n\nb~a\nb
by_length~'\n'.join(sorted(L,key=len))~[...L].sort((x,y)=>x.length-y.length).join('\n')~ccc\na\nbb~a\nbb\nccc
join_csv~', '.join(L)~L.join(', ')~a\nb~a, b
@extractor
emails~' '.join(re.findall(r'[\w.+-]+@[\w-]+\.[A-Za-z]{2,}',s))~(s.match(/[\w.+-]+@[\w-]+\.[A-Za-z]{2,}/g)||[]).join(' ')~hi a@b.com ok~a@b.com
urls~' '.join(re.findall(r'https?://[^\s]+',s))~(s.match(/https?:\/\/[^\s]+/g)||[]).join(' ')~see https://x.io now~https://x.io
hashtags~' '.join(re.findall(r'#\w+',s))~(s.match(/#\w+/g)||[]).join(' ')~go #ai and #py~#ai #py
numbers~' '.join(map(n,a))~a.map(n).join(' ')~a1 b2.5~1 2.5
@validator
ipv4~'valid' if re.fullmatch(r'((25[0-5]|2[0-4]\d|1?\d?\d)\.){3}(25[0-5]|2[0-4]\d|1?\d?\d)',s.strip()) else 'invalid'~/^((25[0-5]|2[0-4]\d|1?\d?\d)\.){3}(25[0-5]|2[0-4]\d|1?\d?\d)$/.test(s.trim())?'valid':'invalid'~192.168.0.1~valid
hexcolor~'valid' if re.fullmatch(r'#([0-9a-fA-F]{3}){1,2}',s.strip()) else 'invalid'~/^#([0-9a-fA-F]{3}){1,2}$/.test(s.trim())?'valid':'invalid'~#ff00aa~valid
brackets~'balanced' if balanced(s) else 'unbalanced'~balanced(s)?'balanced':'unbalanced'~{[()]}~balanced
password~sum([len(s)>=12,bool(re.search('[a-z]',s)),bool(re.search('[A-Z]',s)),bool(re.search(r'\d',s)),bool(re.search('[^A-Za-z0-9]',s))])~[s.length>=12,/[a-z]/.test(s),/[A-Z]/.test(s),/\d/.test(s),/[^A-Za-z0-9]/.test(s)].filter(Boolean).length~Abc1!~4
@datetime_lab
weekday~DAYS[date(s).weekday()]~DAYS[(date(s).getUTCDay()+6)%7]~2026-12-11~Friday
day_of_year~date(s).timetuple().tm_yday~(date(s)-Date.UTC(date(s).getUTCFullYear(),0,1))/864e5+1~2026-02-01~32
days_between~(date(w[1])-date(w[0])).days~(date(w[1])-date(w[0]))/864e5~2026-01-01 2026-03-01~59
leap~'leap' if date(s).year%4==0 and (date(s).year%100 or date(s).year%400==0) else 'common'~(y=>y%4===0&&(y%100||y%400===0)?'leap':'common')(date(s).getUTCFullYear())~2028-01-01~leap
@duration
to_hms~'%02d:%02d:%02d'%(a[0]//3600,a[0]%3600//60,a[0]%60)~[a[0]/3600,a[0]%3600/60,a[0]%60].map(x=>String(Math.floor(x)).padStart(2,'0')).join(':')~3725~01:02:05
to_seconds~a[0]*3600+a[1]*60+a[2]~a[0]*3600+a[1]*60+a[2]~01:02:05~3725
minutes~a[0]/60~a[0]/60~90~1.5
days~a[0]/86400~a[0]/86400~43200~0.5
@set_algebra
union~' '.join(dict.fromkeys(L[0].split()+L[1].split()))~uniq(words(L[0]).concat(words(L[1]))).join(' ')~a b\nb c~a b c
intersection~' '.join(x for x in dict.fromkeys(L[0].split()) if x in L[1].split())~uniq(words(L[0])).filter(x=>words(L[1]).includes(x)).join(' ')~a b\nb c~b
difference~' '.join(x for x in dict.fromkeys(L[0].split()) if x not in L[1].split())~uniq(words(L[0])).filter(x=>!words(L[1]).includes(x)).join(' ')~a b\nb c~a
symmetric~' '.join(sorted(set(L[0].split())^set(L[1].split())))~uniq(words(L[0]).concat(words(L[1]))).filter(x=>words(L[0]).includes(x)!==words(L[1]).includes(x)).sort().join(' ')~a b\nb c~a c
@algorithm
levenshtein~lev(w[0],w[1])~lev(w[0],w[1])~kitten sitting~3
hamming~sum(x!=y for x,y in zip(w[0],w[1]))~[...w[0]].filter((c,i)=>i<w[1].length&&c!==w[1][i]).length~karolin kathrin~3
rle~''.join('%d%s'%(len(m.group(0)),m.group(1)) for m in re.finditer(r'(.)\1*',s))~(s.match(/(.)\1*/g)||[]).map(g=>g.length+g[0]).join('')~aaab~3a1b
unrle~''.join(c*min(int(k),1000) for k,c in re.findall(r'(\d+)(\D)',s))~[...s.matchAll(/(\d+)(\D)/g)].map(m=>m[2].repeat(Math.min(+m[1],1000))).join('')~3a1b~aaab
@probability
ncr~math.comb(int(a[0]),int(a[1]))~fact(a[0])/fact(a[1])/fact(a[0]-a[1])~5 2~10
npr~math.perm(int(a[0]),int(a[1]))~fact(a[0])/fact(a[0]-a[1])~5 2~20
factorial~math.factorial(min(int(a[0]),18))~fact(Math.min(a[0],18))~5~120
binomial~math.comb(int(a[0]),int(a[1]))*a[2]**a[1]*(1-a[2])**(a[0]-a[1])~fact(a[0])/fact(a[1])/fact(a[0]-a[1])*Math.pow(a[2],a[1])*Math.pow(1-a[2],a[0]-a[1])~2 1 0.5~0.5
@electronics
ohm_volts~a[0]*a[1]~a[0]*a[1]~2 5~10
power_vi~a[0]*a[1]~a[0]*a[1]~12 3~36
parallel_r~a[0]*a[1]/(a[0]+a[1])~a[0]*a[1]/(a[0]+a[1])~6 3~2
divider~a[0]*a[2]/(a[1]+a[2])~a[0]*a[2]/(a[1]+a[2])~10 1000 1000~5
@mechanics
force~a[0]*a[1]~a[0]*a[1]~5 2~10
momentum~a[0]*a[1]~a[0]*a[1]~4 3~12
work~a[0]*a[1]~a[0]*a[1]~10 5~50
kinetic~a[0]*a[1]**2/2~a[0]*a[1]**2/2~2 3~9
@kinematics
velocity~a[0]+a[1]*a[2]~a[0]+a[1]*a[2]~5 2 3~11
displacement~a[0]*a[2]+a[1]*a[2]**2/2~a[0]*a[2]+a[1]*a[2]**2/2~5 2 3~24
accel~(a[1]-a[0])/a[2]~(a[1]-a[0])/a[2]~0 20 4~5
avg_speed~a[0]/a[1]~a[0]/a[1]~100 8~12.5
@gravity
potential~a[0]*9.80665*a[1]~a[0]*9.80665*a[1]~2 10~196.133
weight~a[0]*9.80665~a[0]*9.80665~10~98.0665
fall_distance~9.80665*a[0]**2/2~9.80665*a[0]**2/2~2~19.6133
pendulum~6.283185307179586*(a[0]/9.80665)**0.5~6.283185307179586*(a[0]/9.80665)**0.5~1~2.006409
@thermal
heat~a[0]*a[1]*a[2]~a[0]*a[1]*a[2]~2 4186 10~83720
expansion~a[0]*a[1]*a[2]~a[0]*a[1]*a[2]~0.000012 100 50~0.06
carnot~(1-a[1]/a[0])*100~(1-a[1]/a[0])*100~500 300~40
ideal_pressure~a[0]*8.314462618*a[1]/a[2]~a[0]*8.314462618*a[1]/a[2]~1 300 1~2494.338785
@optics
lens_image~a[0]*a[1]/(a[1]-a[0])~a[0]*a[1]/(a[1]-a[0])~10 30~15
magnification~a[0]/a[1]~a[0]/a[1]~15 30~0.5
wavelength~299792458/a[0]~299792458/a[0]~100000000~2.997925
f_number~a[0]/a[1]~a[0]/a[1]~50 25~2
@fluid
pressure~a[0]/a[1]~a[0]/a[1]~100 4~25
hydrostatic~a[0]*9.80665*a[1]~a[0]*9.80665*a[1]~1000 10~98066.5
flow~a[0]*a[1]~a[0]*a[1]~2 3~6
reynolds~a[0]*a[1]*a[2]/a[3]~a[0]*a[1]*a[2]/a[3]~1000 2 0.1 0.001~200000
@chemistry
molarity~a[0]/a[1]~a[0]/a[1]~2 4~0.5
moles~a[0]/a[1]~a[0]/a[1]~36 18~2
dilution~a[0]*a[1]/a[2]~a[0]*a[1]/a[2]~10 5 25~2
yield_pct~a[0]/a[1]*100~a[0]/a[1]*100~8 10~80
@astronomy
escape_velocity~(2*6.6743e-11*a[0]/a[1])**0.5~(2*6.6743e-11*a[0]/a[1])**0.5~5.972e24 6371000~11185.977892
orbit_velocity~(6.6743e-11*a[0]/a[1])**0.5~(6.6743e-11*a[0]/a[1])**0.5~5.972e24 7000000~7545.94684
light_minutes~a[0]/299792.458/60~a[0]/299792.458/60~149597870.7~8.316746
surface_gravity~6.6743e-11*a[0]/a[1]**2~6.6743e-11*a[0]/a[1]**2~5.972e24 6371000~9.819973
@fitness
bmi~a[0]/(a[1]/100)**2~a[0]/(a[1]/100)**2~70 175~22.857143
one_rep_max~a[0]*(1+a[1]/30)~a[0]*(1+a[1]/30)~100 5~116.666667
pace~a[1]/a[0]~a[1]/a[0]~5 30~6
max_heart~220-a[0]~220-a[0]~30~190
@nutrition
protein_g~a[0]*1.6~a[0]*1.6~70~112
carb_kcal~a[0]*4~a[0]*4~50~200
fat_kcal~a[0]*9~a[0]*9~20~180
water_l~a[0]*0.033~a[0]*0.033~70~2.31
@marketing
ctr~a[0]/a[1]*100~a[0]/a[1]*100~50 1000~5
cpc~a[0]/a[1]~a[0]/a[1]~500 250~2
cpm~a[0]/a[1]*1000~a[0]/a[1]*1000~50 10000~5
conversion~a[0]/a[1]*100~a[0]/a[1]*100~20 400~5
@saas
ltv~a[0]*a[1]/a[2]~a[0]*a[1]/a[2]~50 0.8 0.05~800
cac~a[0]/a[1]~a[0]/a[1]~10000 50~200
arr~a[0]*12~a[0]*12~5000~60000
churn_pct~a[0]/a[1]*100~a[0]/a[1]*100~5 200~2.5
@accounting
current_ratio~a[0]/a[1]~a[0]/a[1]~200 100~2
debt_equity~a[0]/a[1]~a[0]/a[1]~50 100~0.5
gross_margin~(a[0]-a[1])/a[0]*100~(a[0]-a[1])/a[0]*100~100 60~40
asset_turnover~a[0]/a[1]~a[0]/a[1]~500 250~2
@investing
dividend_yield~a[0]/a[1]*100~a[0]/a[1]*100~5 100~5
pe_ratio~a[0]/a[1]~a[0]/a[1]~100 5~20
roi~(a[1]-a[0])/a[0]*100~(a[1]-a[0])/a[0]*100~100 130~30
real_return~((1+a[0]/100)/(1+a[1]/100)-1)*100~((1+a[0]/100)/(1+a[1]/100)-1)*100~10 6~3.773585
@retail
discount~a[0]*(1-a[1]/100)~a[0]*(1-a[1]/100)~1000 15~850
markup~a[0]*(1+a[1]/100)~a[0]*(1+a[1]/100)~80 25~100
sell_through~a[0]/a[1]*100~a[0]/a[1]*100~60 80~75
basket~a[0]/a[1]~a[0]/a[1]~5000 40~125
@logistics
cbm~a[0]*a[1]*a[2]/1000000~a[0]*a[1]*a[2]/1000000~100 50 40~0.2
volumetric~a[0]*a[1]*a[2]/5000~a[0]*a[1]*a[2]/5000~60 40 40~19.2
reorder~a[0]*a[1]+a[2]~a[0]*a[1]+a[2]~40 7 100~380
turnover~a[0]/a[1]~a[0]/a[1]~900 150~6
@construction
concrete~a[0]*a[1]*a[2]~a[0]*a[1]*a[2]~5 3 0.2~3
bricks~a[0]*50~a[0]*50~10~500
paint~a[0]*a[1]/10~a[0]*a[1]/10~50 2~10
tiles~a[0]/a[1]~a[0]/a[1]~20 0.25~80
@agriculture
yield_ha~a[0]/a[1]~a[0]/a[1]~5000 2~2500
seed_kg~a[0]*a[1]~a[0]*a[1]~2 25~50
plants~a[0]/(a[1]*a[2])~a[0]/(a[1]*a[2])~100 0.5 0.5~400
irrigation_l~a[0]*a[1]~a[0]*a[1]~100 5~500
@travel
fuel_needed~a[0]/a[1]~a[0]/a[1]~300 15~20
trip_cost~a[0]/a[1]*a[2]~a[0]/a[1]*a[2]~300 15 100~2000
travel_hours~a[0]/a[1]~a[0]/a[1]~240 60~4
split~a[0]/a[1]~a[0]/a[1]~900 3~300
@energy_bill
kwh~a[0]*a[1]*a[2]/1000~a[0]*a[1]*a[2]/1000~1500 8 30~360
cost~a[0]*a[1]~a[0]*a[1]~360 8~2880
solar_kwh~a[0]*a[1]*0.75~a[0]*a[1]*0.75~3 5~11.25
battery_hours~a[0]*a[1]/a[2]~a[0]*a[1]/a[2]~12 100 60~20
@networking
download_secs~a[0]*8/a[1]~a[0]*8/a[1]~100 50~16
hosts~2**(32-a[0])-2~2**(32-a[0])-2~24~254
bandwidth~a[0]*8/a[1]~a[0]*8/a[1]~500 40~100
uptime_down_min~(100-a[0])/100*43200~(100-a[0])/100*43200~99.9~43.2
@media
bitrate_mb~a[0]*a[1]/8~a[0]*a[1]/8~8 60~60
aspect_height~a[0]*9/16~a[0]*9/16~1920~1080
megapixels~a[0]*a[1]/1000000~a[0]*a[1]/1000000~4000 3000~12
ppi~(a[0]**2+a[1]**2)**0.5/a[2]~(a[0]**2+a[1]**2)**0.5/a[2]~300 400 5~100
@geometry_3d
cube~a[0]**3~a[0]**3~3~27
sphere~4.1887902047863905*a[0]**3~4.1887902047863905*a[0]**3~3~113.097336
cylinder~3.141592653589793*a[0]**2*a[1]~3.141592653589793*a[0]**2*a[1]~2 5~62.831853
cone~3.141592653589793*a[0]**2*a[1]/3~3.141592653589793*a[0]**2*a[1]/3~3 4~37.699112
@progression
arith_term~a[0]+(a[2]-1)*a[1]~a[0]+(a[2]-1)*a[1]~2 3 5~14
arith_sum~a[2]*(2*a[0]+(a[2]-1)*a[1])/2~a[2]*(2*a[0]+(a[2]-1)*a[1])/2~1 1 100~5050
geo_term~a[0]*a[1]**(a[2]-1)~a[0]*a[1]**(a[2]-1)~2 3 4~54
geo_sum~a[0]*(a[1]**a[2]-1)/(a[1]-1)~a[0]*(a[1]**a[2]-1)/(a[1]-1)~1 2 10~1023
"""

ADV2 = r"""
@supply_chain
safety_stock~a[0]*a[1]*math.sqrt(a[2])~a[0]*a[1]*Math.sqrt(a[2])~1.65 10 7~43.654897
reorder_point~a[0]*a[1]+a[2]~a[0]*a[1]+a[2]~20 7 15~155
days_cover~a[0]/a[1]~a[0]/a[1]~1200 40~30
stock_turn~a[0]/a[1]~a[0]/a[1]~500000 125000~4
fill_rate_pct~a[0]/a[1]*100~a[0]/a[1]*100~940 1000~94
trucks_needed~math.ceil(a[0]/a[1])~Math.ceil(a[0]/a[1])~4300 1000~5
pallets_needed~math.ceil(a[0]/a[1])~Math.ceil(a[0]/a[1])~600 48~13
cases_to_pieces~a[0]*a[1]~a[0]*a[1]~48 12~576
shrinkage_pct~(a[0]-a[1])/a[0]*100~(a[0]-a[1])/a[0]*100~1000 982~1.8
expiry_days~(datetime.date.fromisoformat(w[1])-datetime.date.fromisoformat(w[0])).days~Math.round((date(w[1])-date(w[0]))/864e5)~2026-12-11 2027-03-01~80
expiry_status~(lambda k: 'expired' if k<0 else ('near-expiry' if k<=30 else 'ok'))((datetime.date.fromisoformat(w[1])-datetime.date.fromisoformat(w[0])).days)~((k)=>k<0?'expired':(k<=30?'near-expiry':'ok'))(Math.round((date(w[1])-date(w[0]))/864e5))~2026-12-11 2027-01-05~near-expiry
fefo_order~' '.join(sorted(w))~[...w].sort().join(' ')~2027-03-01 2026-12-20 2027-01-15~2026-12-20 2027-01-15 2027-03-01
@bangla_lab
to_bangla_digits~re.sub(r'[0-9]', lambda m: '০১২৩৪৫৬৭৮৯'[int(m.group())], s)~s.replace(/[0-9]/g,c=>'০১২৩৪৫৬৭৮৯'[+c])~Order 2026 qty 45~Order ২০২৬ qty ৪৫
to_english_digits~re.sub(r'[০-৯]', lambda m: str('০১২৩৪৫৬৭৮৯'.index(m.group())), s)~s.replace(/[০-৯]/g,c=>'০১২৩৪৫৬৭৮৯'.indexOf(c))~২০২৬ সাল ৪৫~2026 সাল 45
indian_grouping~(lambda t: (re.sub(r'(?<=\d)(?=(\d\d)+$)', ',', t[:-3])+','+t[-3:]) if len(t)>3 else t)(str(int(a[0])))~((t)=>t.length>3?t.slice(0,-3).replace(/(?<=\d)(?=(\d\d)+$)/g,',')+','+t.slice(-3):t)(String(Math.trunc(a[0])))~12345678~1,23,45,678
gst_base~a[0]/(1+a[1]/100)~a[0]/(1+a[1]/100)~1180 18~1000
gst_amount~a[0]-a[0]/(1+a[1]/100)~a[0]-a[0]/(1+a[1]/100)~1180 18~180
bn_weekday~['সোমবার','মঙ্গলবার','বুধবার','বৃহস্পতিবার','শুক্রবার','শনিবার','রবিবার'][datetime.date.fromisoformat(w[0]).weekday()]~['রবিবার','সোমবার','মঙ্গলবার','বুধবার','বৃহস্পতিবার','শুক্রবার','শনিবার'][date(w[0]).getUTCDay()]~2026-12-11~শুক্রবার
@web_dev
slugify~re.sub(r'-+','-',re.sub(r'[^a-z0-9]+','-',s.lower())).strip('-')~s.toLowerCase().replace(/[^a-z0-9]+/g,'-').replace(/-+/g,'-').replace(/^-|-$/g,'')~Hello, World! 2026~hello-world-2026
px_to_rem~a[0]/(a[1] if len(a)>1 else 16)~a[0]/(a.length>1?a[1]:16)~24 16~1.5
rem_to_px~a[0]*(a[1] if len(a)>1 else 16)~a[0]*(a.length>1?a[1]:16)~1.5 16~24
reading_minutes~max(1,math.ceil(len(w)/200))~Math.max(1,Math.ceil(w.length/200))~one two three~1
meta_title_check~(lambda k: 'ok' if 30<=k<=60 else ('too short' if k<30 else 'too long'))(len(s.strip()))~((k)=>k>=30&&k<=60?'ok':(k<30?'too short':'too long'))(s.trim().length)~Free Online Unit Converter and Calculator~ok
url_host~re.sub(r'^https?://([^/:?#]+).*$', r'\1', s.strip())~s.trim().replace(/^https?:\/\/([^\/:?#]+).*$/,'$1')~https://docs.example.com:8080/a/b?x=1~docs.example.com
hex_to_rgb_css~'rgb(%d, %d, %d)' % (int(s.strip()[1:3],16),int(s.strip()[3:5],16),int(s.strip()[5:7],16))~'rgb('+parseInt(s.trim().slice(1,3),16)+', '+parseInt(s.trim().slice(3,5),16)+', '+parseInt(s.trim().slice(5,7),16)+')'~#0b6e4f~rgb(11, 110, 79)
http_status~{'200':'OK','201':'Created','204':'No Content','301':'Moved Permanently','302':'Found','304':'Not Modified','400':'Bad Request','401':'Unauthorized','403':'Forbidden','404':'Not Found','405':'Method Not Allowed','409':'Conflict','422':'Unprocessable Entity','429':'Too Many Requests','500':'Internal Server Error','502':'Bad Gateway','503':'Service Unavailable','504':'Gateway Timeout'}.get(s.strip(),'Unknown')~({'200':'OK','201':'Created','204':'No Content','301':'Moved Permanently','302':'Found','304':'Not Modified','400':'Bad Request','401':'Unauthorized','403':'Forbidden','404':'Not Found','405':'Method Not Allowed','409':'Conflict','422':'Unprocessable Entity','429':'Too Many Requests','500':'Internal Server Error','502':'Bad Gateway','503':'Service Unavailable','504':'Gateway Timeout'})[s.trim()]||'Unknown'~429~Too Many Requests
semver_minor~(lambda p: '%d.%d.0' % (int(p[0]), int(p[1])+1))(s.strip().split('.'))~((p)=>p[0]+'.'+(+p[1]+1)+'.0')(s.trim().split('.'))~1.4.2~1.5.0
semver_patch~(lambda p: '%d.%d.%d' % (int(p[0]), int(p[1]), int(p[2])+1))(s.strip().split('.'))~((p)=>p[0]+'.'+p[1]+'.'+(+p[2]+1))(s.trim().split('.'))~1.4.2~1.4.3
bytes_human~(lambda i: n(round(a[0]/1024**i,2))+' '+['B','KB','MB','GB','TB','PB'][i])(min(5,(int(a[0]).bit_length()-1)//10 if a[0]>=1 else 0))~((i)=>n(Math.round(a[0]/1024**i*100)/100)+' '+['B','KB','MB','GB','TB','PB'][i])(Math.min(5,a[0]>=1?Math.floor(Math.floor(Math.log2(a[0]))/10):0))~1536000~1.46 MB
base64_encode~base64.b64encode(s.encode()).decode()~btoa(s)~swarm engine~c3dhcm0gZW5naW5l
base64_decode~base64.b64decode(s.strip()).decode()~atob(s.trim())~c3dhcm0gZW5naW5l~swarm engine
@devops_lab
downtime_min_per_year~(100-a[0])/100*525600~(100-a[0])/100*525600~99.9~525.6
downtime_min_per_month~(100-a[0])/100*43200~(100-a[0])/100*43200~99.95~21.6
error_budget_min~(100-a[0])/100*a[1]*1440~(100-a[0])/100*a[1]*1440~99.9 30~43.2
requests_per_day~a[0]*86400~a[0]*86400~250~21600000
transfer_hours~a[0]*8000/a[1]/3600~a[0]*8000/a[1]/3600~500 100~11.111111
ipv4_to_int~sum(int(x)<<(8*(3-i)) for i,x in enumerate(s.strip().split('.')))~s.trim().split('.').reduce((p,x)=>p*256+ +x,0)~192.168.1.10~3232235786
int_to_ipv4~'.'.join(str((int(a[0])>>(8*k))&255) for k in (3,2,1,0))~[3,2,1,0].map(k=>Math.floor(a[0]/256**k)%256).join('.')~3232235786~192.168.1.10
is_private_ip~'yes' if re.match(r'^(10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.)', s.strip()) else 'no'~/^(10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.)/.test(s.trim())?'yes':'no'~192.168.1.10~yes
nines_needed~math.ceil(-math.log10(1-a[0]/100))~Math.ceil(-Math.log10(1-a[0]/100))~99.99~4
@data_science
zscores~' '.join(n((x-sum(a)/len(a))/math.sqrt(sum((y-sum(a)/len(a))**2 for y in a)/len(a))) for x in a)~a.map(x=>n((x-sum(a)/a.length)/Math.sqrt(sum(a.map(y=>(y-sum(a)/a.length)**2))/a.length))).join(' ')~2 4 4 4 5 5 7 9~-1.5 -0.5 -0.5 -0.5 0 0 1 2
minmax~' '.join(n((x-min(a))/(max(a)-min(a))) for x in a)~a.map(x=>n((x-Math.min(...a))/(Math.max(...a)-Math.min(...a)))).join(' ')~10 20 30~0 0.5 1
percentile~(lambda v,k: v[int(k)]+(v[min(int(k)+1,len(v)-1)]-v[int(k)])*(k-int(k)))(sorted(a[1:]),(len(a)-2)*a[0]/100)~((v,k)=>v[Math.floor(k)]+(v[Math.min(Math.floor(k)+1,v.length-1)]-v[Math.floor(k)])*(k-Math.floor(k)))(srt(a.slice(1)),(a.length-2)*a[0]/100)~90 1 2 3 4 5 6 7 8 9 10~9.1
data_range~max(a)-min(a)~Math.max(...a)-Math.min(...a)~4 9 1 7~8
moving_average~' '.join(n(sum(a[1+i:1+i+int(a[0])])/int(a[0])) for i in range(len(a)-int(a[0])))~rng(0,a.length-a[0]-1).map(i=>n(sum(a.slice(1+i,1+i+a[0]))/a[0])).join(' ')~3 1 2 3 4 5 6~2 3 4 5
cumulative~' '.join(n(sum(a[:i+1])) for i in range(len(a)))~a.map((_,i)=>n(sum(a.slice(0,i+1)))).join(' ')~1 2 3 4~1 3 6 10
correlation~(lambda x,y: sum((p-sum(x)/len(x))*(q-sum(y)/len(y)) for p,q in zip(x,y))/math.sqrt(sum((p-sum(x)/len(x))**2 for p in x)*sum((q-sum(y)/len(y))**2 for q in y)))(a[:len(a)//2],a[len(a)//2:])~((x,y)=>sum(x.map((p,i)=>(p-sum(x)/x.length)*(y[i]-sum(y)/y.length)))/Math.sqrt(sum(x.map(p=>(p-sum(x)/x.length)**2))*sum(y.map(q=>(q-sum(y)/y.length)**2))))(a.slice(0,Math.floor(a.length/2)),a.slice(Math.floor(a.length/2)))~1 2 3 4 2 4 6 9~0.994377
entropy_bits~-sum(p*math.log2(p) for p in a if p>0)~-sum(a.filter(p=>p>0).map(p=>p*Math.log2(p)))~0.5 0.25 0.25~1.5
mode~sorted(set(a), key=lambda x:(-a.count(x),x))[0]~uniq(a).sort((x,y)=>cnt(a,y)-cnt(a,x)||x-y)[0]~3 1 3 2 2 3~3
std_dev~math.sqrt(sum((x-sum(a)/len(a))**2 for x in a)/len(a))~Math.sqrt(sum(a.map(x=>(x-sum(a)/a.length)**2))/a.length)~2 4 4 4 5 5 7 9~2
@ai_lab
softmax~' '.join(n(math.exp(x)/sum(math.exp(y) for y in a)) for x in a)~a.map(x=>n(Math.exp(x)/sum(a.map(y=>Math.exp(y))))).join(' ')~1 2 3~0.090031 0.244728 0.665241
sigmoid~1/(1+math.exp(-a[0]))~1/(1+Math.exp(-a[0]))~0.8~0.689974
relu~max(0,a[0])~Math.max(0,a[0])~-3~0
cosine_similarity~(lambda x,y: sum(p*q for p,q in zip(x,y))/(math.sqrt(sum(p*p for p in x))*math.sqrt(sum(q*q for q in y))))(a[:len(a)//2],a[len(a)//2:])~((x,y)=>sum(x.map((p,i)=>p*y[i]))/(Math.sqrt(sum(x.map(p=>p*p)))*Math.sqrt(sum(y.map(q=>q*q)))))(a.slice(0,Math.floor(a.length/2)),a.slice(Math.floor(a.length/2)))~1 2 3 2 1 0~0.478091
f1_score~2*a[0]/(2*a[0]+a[1]+a[2])~2*a[0]/(2*a[0]+a[1]+a[2])~80 10 20~0.842105
precision~a[0]/(a[0]+a[1])~a[0]/(a[0]+a[1])~80 10 20~0.888889
recall~a[0]/(a[0]+a[2])~a[0]/(a[0]+a[2])~80 10 20~0.8
tokens_estimate~math.ceil(len(s)/4)~Math.ceil(s.length/4)~The quick brown fox jumps over the lazy dog~11
log_loss~-sum(math.log(p) for p in a)/len(a)~-sum(a.map(p=>Math.log(p)))/a.length~0.9 0.8 0.7~0.228393
cosine_lr~a[0]*0.5*(1+math.cos(math.pi*a[1]/a[2]))~a[0]*0.5*(1+Math.cos(Math.PI*a[1]/a[2]))~0.001 50 100~0.0005
model_memory_gb~a[0]*a[1]~a[0]*a[1]~7 2~14
@geo_lab
haversine_km~(lambda r: 2*6371.0088*math.asin(math.sqrt(math.sin((r(a[2])-r(a[0]))/2)**2+math.cos(r(a[0]))*math.cos(r(a[2]))*math.sin((r(a[3])-r(a[1]))/2)**2)))(math.radians)~((r)=>2*6371.0088*Math.asin(Math.sqrt(Math.sin((r(a[2])-r(a[0]))/2)**2+Math.cos(r(a[0]))*Math.cos(r(a[2]))*Math.sin((r(a[3])-r(a[1]))/2)**2)))(x=>x*Math.PI/180)~22.5726 88.3639 11.6234 92.7265~1302.470656
bearing_deg~(lambda r: (math.degrees(math.atan2(math.sin(r(a[3]-a[1]))*math.cos(r(a[2])), math.cos(r(a[0]))*math.sin(r(a[2]))-math.sin(r(a[0]))*math.cos(r(a[2]))*math.cos(r(a[3]-a[1]))))+360)%360)(math.radians)~((r)=>(Math.atan2(Math.sin(r(a[3]-a[1]))*Math.cos(r(a[2])),Math.cos(r(a[0]))*Math.sin(r(a[2]))-Math.sin(r(a[0]))*Math.cos(r(a[2]))*Math.cos(r(a[3]-a[1])))*180/Math.PI+360)%360)(x=>x*Math.PI/180)~22.5726 88.3639 11.6234 92.7265~158.468865
dd_to_dms~(lambda v: '%d %d %s' % (int(v), int((v-int(v))*60), n(round(((v-int(v))*60-int((v-int(v))*60))*60,2))))(abs(a[0]))~((v)=>Math.trunc(v)+' '+Math.trunc((v-Math.trunc(v))*60)+' '+n(Math.round(((v-Math.trunc(v))*60-Math.trunc((v-Math.trunc(v))*60))*60*100)/100))(Math.abs(a[0]))~11.6234~11 37 24.24
utm_zone~int((a[0]+180)//6)+1~Math.floor((a[0]+180)/6)+1~88.36~45
km_to_nautical_miles~a[0]/1.852~a[0]/1.852~1300~701.943844
@calendar_lab
business_days~(lambda d1,d2: sum(1 for i in range((d2-d1).days) if (d1+datetime.timedelta(days=i)).weekday()<5))(datetime.date.fromisoformat(w[0]),datetime.date.fromisoformat(w[1]))~((d1,d2)=>rng(0,Math.round((d2-d1)/864e5)-1).filter(i=>{const k=new Date(d1.getTime()+i*864e5).getUTCDay();return k>0&&k<6;}).length)(date(w[0]),date(w[1]))~2026-12-07 2026-12-14~5
add_days~(datetime.date.fromisoformat(w[0])+datetime.timedelta(days=int(w[1]))).isoformat()~new Date(date(w[0]).getTime()+w[1]*864e5).toISOString().slice(0,10)~2026-12-11 30~2027-01-10
iso_week~datetime.date.fromisoformat(w[0]).isocalendar()[1]~((d)=>{const t=new Date(d);t.setUTCDate(t.getUTCDate()+4-(t.getUTCDay()||7));const y=new Date(Date.UTC(t.getUTCFullYear(),0,1));return Math.ceil(((t-y)/864e5+1)/7);})(date(w[0]))~2026-12-11~50
age_years~(lambda b,t: t.year-b.year-((t.month,t.day)<(b.month,b.day)))(datetime.date.fromisoformat(w[0]),datetime.date.fromisoformat(w[1]))~((b,t)=>t.getUTCFullYear()-b.getUTCFullYear()-((t.getUTCMonth()*100+t.getUTCDate())<(b.getUTCMonth()*100+b.getUTCDate())?1:0))(date(w[0]),date(w[1]))~1990-05-20 2026-12-11~36
days_in_month~(datetime.date(int(a[0])+(a[1]==12), a[1]%12+1, 1)-datetime.date(int(a[0]), a[1], 1)).days~new Date(Date.UTC(a[0],a[1],0)).getUTCDate()~2028 2~29
quarter~(a[0]-1)//3+1~Math.floor((a[0]-1)/3)+1~11~4
india_fiscal_year~(lambda d: (lambda y: '%d-%02d' % (y,(y+1)%100))(d.year if d.month>=4 else d.year-1))(datetime.date.fromisoformat(w[0]))~((d)=>((y)=>y+'-'+String((y+1)%100).padStart(2,'0'))(d.getUTCMonth()>=3?d.getUTCFullYear():d.getUTCFullYear()-1))(date(w[0]))~2026-12-11~2026-27
@security_lab
password_bits~round(len(s)*math.log2((26 if re.search('[a-z]',s) else 0)+(26 if re.search('[A-Z]',s) else 0)+(10 if re.search('[0-9]',s) else 0)+(32 if re.search('[^A-Za-z0-9]',s) else 0)),1)~Math.round(s.length*Math.log2((/[a-z]/.test(s)?26:0)+(/[A-Z]/.test(s)?26:0)+(/[0-9]/.test(s)?10:0)+(/[^A-Za-z0-9]/.test(s)?32:0))*10)/10~Tr0ub4dor&3~72.1
mask_email~re.sub(r'^(.).*(@.*)$', r'\1***\2', s.strip())~s.trim().replace(/^(.).*(@.*)$/,'$1***$2')~ajoy.sample@example.com~a***@example.com
mask_card~'**** **** **** '+re.sub(r'\D','',s)[-4:]~'**** **** **** '+s.replace(/\D/g,'').slice(-4)~4539 1488 0343 6467~**** **** **** 6467
passphrase_bits~a[0]*math.log2(a[1])~a[0]*Math.log2(a[1])~5 7776~64.624063
brute_force_years~2**a[0]/2/a[1]/31557600~2**a[0]/2/a[1]/31557600~64 1e10~29.227102
"""

ADV3 = r"""
@string_forensics
char_count~len(s)~s.length~hello world~11
unique_chars~len(set(s))~new Set(s).size~hello world~8
is_palindrome~'yes' if (lambda t: t==t[::-1])(re.sub(r'[^a-z0-9]','',s.lower())) else 'no'~((t)=>t===[...t].reverse().join('')?'yes':'no')(s.toLowerCase().replace(/[^a-z0-9]/g,''))~A man, a plan, a canal: Panama~yes
reverse_words~' '.join(w[::-1])~[...w].reverse().join(' ')~one two three~three two one
reverse_text~s[::-1]~[...s].reverse().join('')~swarm~mraws
vowel_ratio~sum(c in 'aeiou' for c in s.lower())/max(1,len(re.sub(r'[^a-z]','',s.lower())))~[...s.toLowerCase()].filter(c=>'aeiou'.includes(c)).length/Math.max(1,s.toLowerCase().replace(/[^a-z]/g,'').length)~hello world~0.3
@money_percent
percent_change~(a[1]-a[0])/a[0]*100~(a[1]-a[0])/a[0]*100~80 100~25
percent_of~a[0]*a[1]/100~a[0]*a[1]/100~15 240~36
reverse_percent~a[0]/(1+a[1]/100)~a[0]/(1+a[1]/100)~118 18~100
markup_to_margin~a[0]/(100+a[0])*100~a[0]/(100+a[0])*100~25~20
margin_to_markup~a[0]/(100-a[0])*100~a[0]/(100-a[0])*100~20~25
rule_of_72~72/a[0]~72/a[0]~12~6
discount_chain~100-100*(1-a[0]/100)*(1-a[1]/100)~100-100*(1-a[0]/100)*(1-a[1]/100)~20 10~28
@loan_lab
simple_interest~a[0]*a[1]*a[2]/100~a[0]*a[1]*a[2]/100~50000 8 3~12000
apr_to_apy~((1+a[0]/1200)**12-1)*100~((1+a[0]/1200)**12-1)*100~12~12.682503
apy_to_apr~((1+a[0]/100)**(1/12)-1)*1200~((1+a[0]/100)**(1/12)-1)*1200~12.5~11.836297
balance_after~a[0]*(1+a[1]/1200)**a[3]-a[2]*((1+a[1]/1200)**a[3]-1)/(a[1]/1200)~a[0]*(1+a[1]/1200)**a[3]-a[2]*((1+a[1]/1200)**a[3]-1)/(a[1]/1200)~500000 10 10623.52 12~418865.969774
total_interest~a[0]*a[1]/1200/(1-(1+a[1]/1200)**(0-a[2]))*a[2]-a[0]~a[0]*a[1]/1200/(1-(1+a[1]/1200)**(0-a[2]))*a[2]-a[0]~500000 10 60~137411.341338
doubling_years~math.log(2)/math.log(1+a[0]/100)~Math.log(2)/Math.log(1+a[0]/100)~8~9.006468
@time_lab
seconds_to_dhms~'%dd %02d:%02d:%02d' % (a[0]//86400, a[0]%86400//3600, a[0]%3600//60, a[0]%60)~Math.floor(a[0]/86400)+'d '+String(Math.floor(a[0]%86400/3600)).padStart(2,'0')+':'+String(Math.floor(a[0]%3600/60)).padStart(2,'0')+':'+String(a[0]%60).padStart(2,'0')~183725~2d 03:02:05
hhmm_to_minutes~int(w[0].split(':')[0])*60+int(w[0].split(':')[1])~+w[0].split(':')[0]*60+ +w[0].split(':')[1]~07:45~465
minutes_to_hhmm~'%02d:%02d' % (a[0]//60, a[0]%60)~String(Math.floor(a[0]/60)).padStart(2,'0')+':'+String(a[0]%60).padStart(2,'0')~465~07:45
work_hours~((int(w[1][:2])*60+int(w[1][3:5]))-(int(w[0][:2])*60+int(w[0][3:5])))/60~((+w[1].slice(0,2)*60+ +w[1].slice(3,5))-(+w[0].slice(0,2)*60+ +w[0].slice(3,5)))/60~09:30 18:00~8.5
time_add_minutes~(lambda t: '%02d:%02d' % ((t//60)%24, t%60))(int(w[0][:2])*60+int(w[0][3:5])+int(w[1]))~((t)=>String(Math.floor(t/60)%24).padStart(2,'0')+':'+String(t%60).padStart(2,'0'))(+w[0].slice(0,2)*60+ +w[0].slice(3,5)+ +w[1])~22:30 150~01:00
@text_stats
sentence_count~len(re.findall(r'[.!?]+(?:\s|$)', s))~(s.match(/[.!?]+(?:\s|$)/g)||[]).length~Hi there. How are you? Fine!~3
avg_word_len~sum(len(x) for x in w)/max(1,len(w))~sum(w.map(x=>x.length))/Math.max(1,w.length)~the quick brown fox~4
line_count~len([l for l in L if l.strip()])~L.filter(l=>l.trim()).length~a\nb\n\nc~3
longest_line_len~max(len(l) for l in L)~Math.max(...L.map(l=>l.length))~ab\nabcd\nabc~4
top_word~sorted(set(w), key=lambda x:(-w.count(x),x))[0]~uniq(w).sort((x,y)=>cnt(w,y)-cnt(w,x)||(x<y?-1:(x>y?1:0)))[0]~to be or not to be to~to
@bit_tricks
is_power_of_two~'yes' if int(a[0])>0 and int(a[0])&(int(a[0])-1)==0 else 'no'~a[0]>0&&(a[0]&(a[0]-1))===0?'yes':'no'~1024~yes
next_pow2~1<<(int(a[0])-1).bit_length()~2**Math.ceil(Math.log2(a[0]))~1000~1024
bits_needed~int(a[0]).bit_length()~Math.floor(Math.log2(a[0]))+1~255~8
parity~bin(int(a[0])).count('1')%2~(a[0].toString(2).split('1').length-1)%2~7~1
set_bit~int(a[0])|(1<<int(a[1]))~a[0]|(1<<a[1])~8 1~10
@combinatorics
catalan~math.comb(2*int(a[0]),int(a[0]))//(int(a[0])+1)~rng(1,a[0]).reduce((p,k)=>p*(a[0]+k)/k,1)/(a[0]+1)~6~132
derangements~round(math.factorial(int(a[0]))/math.e)~Math.round(fact(a[0])/Math.E)~5~44
pascal_row~' '.join(str(math.comb(int(a[0]),k)) for k in range(int(a[0])+1))~rng(0,a[0]).map(k=>n(rng(1,k).reduce((p,i)=>p*(a[0]-k+i)/i,1))).join(' ')~5~1 5 10 10 5 1
multinomial~math.factorial(int(sum(a)))//math.prod(math.factorial(int(x)) for x in a)~fact(sum(a))/a.reduce((p,x)=>p*fact(x),1)~2 1 1~12
circular_arrangements~math.factorial(int(a[0])-1)~fact(a[0]-1)~6~120
@distributions
normal_pdf~math.exp(-((a[0]-a[1])/a[2])**2/2)/(a[2]*math.sqrt(2*math.pi))~Math.exp(-(((a[0]-a[1])/a[2])**2)/2)/(a[2]*Math.sqrt(2*Math.PI))~1 0 1~0.241971
normal_cdf~(lambda erfa: 0.5*(1+erfa((a[0]-a[1])/a[2]/math.sqrt(2))))((lambda x: (lambda t: math.copysign(1-(((((1.061405429*t-1.453152027)*t+1.421413741)*t-0.284496736)*t+0.254829592)*t)*math.exp(-x*x),x))(1/(1+0.3275911*abs(x)))))~((erfa)=>0.5*(1+erfa((a[0]-a[1])/a[2]/Math.SQRT2)))(((x)=>((t)=>Math.sign(x)*(1-(((((1.061405429*t-1.453152027)*t+1.421413741)*t-0.284496736)*t+0.254829592)*t)*Math.exp(-x*x)))(1/(1+0.3275911*Math.abs(x)))))~1.96 0 1~0.975002
poisson_pmf~math.exp(-a[0])*a[0]**a[1]/math.factorial(int(a[1]))~Math.exp(-a[0])*a[0]**a[1]/fact(a[1])~3 2~0.224042
exponential_cdf~1-math.exp(-a[0]*a[1])~1-Math.exp(-a[0]*a[1])~0.5 3~0.77687
binomial_pmf~math.comb(int(a[0]),int(a[1]))*a[2]**a[1]*(1-a[2])**(a[0]-a[1])~fact(a[0])/(fact(a[1])*fact(a[0]-a[1]))*a[2]**a[1]*(1-a[2])**(a[0]-a[1])~10 3 0.4~0.214991
@physics_lab
photon_energy_ev~1239.84198/a[0]~1239.84198/a[0]~550~2.254258
freq_to_wavelength_m~299792458/a[0]~299792458/a[0]~1e8~2.997925
schwarzschild_radius_m~2*6.6743e-11*a[0]/299792458**2~2*6.6743e-11*a[0]/299792458**2~1.989e30~2954.126555
kepler_period_years~a[0]**1.5~a[0]**1.5~5.2~11.857824
terminal_velocity_ms~math.sqrt(2*a[0]*9.80665/(1.225*a[1]*a[2]))~Math.sqrt(2*a[0]*9.80665/(1.225*a[1]*a[2]))~80 1 0.7~42.776305
decibel_ratio~10*math.log10(a[0])~10*Math.log10(a[0])~100~20
@chem_lab
ph_from_h~-math.log10(a[0])~-Math.log10(a[0])~0.001~3
h_from_ph~10**(-a[0])~10**(-a[0])~3~0.001
ideal_gas_moles~a[0]*a[1]/(0.082057*a[2])~a[0]*a[1]/(0.082057*a[2])~1 22.4 273.15~0.999381
half_life_remaining~a[0]*0.5**(a[1]/a[2])~a[0]*0.5**(a[1]/a[2])~100 15 5~12.5
arrhenius_k~a[0]*math.exp(-a[1]/(8.314*a[2]))~a[0]*Math.exp(-a[1]/(8.314*a[2]))~1e13 75000 300~0.872707
percent_by_mass~a[0]/(a[0]+a[1])*100~a[0]/(a[0]+a[1])*100~5 95~5
@color_math
rgb_to_hex~'#%02x%02x%02x' % (int(a[0]),int(a[1]),int(a[2]))~'#'+a.slice(0,3).map(x=>x.toString(16).padStart(2,'0')).join('')~11 110 79~#0b6e4f
hex_to_rgb~' '.join(str(int(s.strip()[i:i+2],16)) for i in (1,3,5))~[1,3,5].map(i=>parseInt(s.trim().slice(i,i+2),16)).join(' ')~#0b6e4f~11 110 79
gray_luma~round(0.299*a[0]+0.587*a[1]+0.114*a[2])~Math.round(0.299*a[0]+0.587*a[1]+0.114*a[2])~11 110 79~77
invert_rgb~' '.join(str(255-int(x)) for x in a[:3])~a.slice(0,3).map(x=>255-x).join(' ')~11 110 79~244 145 176
mix_rgb~' '.join(str(round((a[i]+a[i+3])/2)) for i in range(3))~[0,1,2].map(i=>Math.round((a[i]+a[i+3])/2)).join(' ')~10 20 30 20 40 60~15 30 45
@regex_tools
digits_count~len(re.findall(r'\d', s))~(s.match(/\d/g)||[]).length~Order 2026-12-11 qty 45~10
extract_iso_dates~' '.join(re.findall(r'\d{4}-\d{2}-\d{2}', s))~(s.match(/\d{4}-\d{2}-\d{2}/g)||[]).join(' ')~Packed 2026-12-11 expires 2027-03-01 ok~2026-12-11 2027-03-01
strip_html~re.sub(r'<[^>]+>', '', s)~s.replace(/<[^>]+>/g,'')~<p>Hello <b>world</b></p>~Hello world
collapse_spaces~re.sub(r'\s+',' ',s).strip()~s.replace(/\s+/g,' ').trim()~  too    many   spaces  ~too many spaces
phone_digits~re.sub(r'\D','',s)~s.replace(/\D/g,'')~+91 (98765) 43210~919876543210
@markdown_tools
heading_count~len(re.findall(r'^#{1,6} ', s, re.M))~(s.match(/^#{1,6} /gm)||[]).length~# Title\ntext\n## Sub\n### Deep~3
link_count~len(re.findall(r'\[[^\]]+\]\([^)]+\)', s))~(s.match(/\[[^\]]+\]\([^)]+\)/g)||[]).length~[a](http://x.com) and [b](http://y.com) plain~2
checklist_progress~'%d/%d' % (len(re.findall(r'- \[x\]', s)), len(re.findall(r'- \[[ x]\]', s)))~((s.match(/- \[x\]/g)||[]).length)+'/'+((s.match(/- \[[ x]\]/g)||[]).length)~- [x] a\n- [ ] b\n- [x] c~2/3
strip_md~re.sub(r'[*_`#>]', '', s)~s.replace(/[*_`#>]/g,'')~# Hello **bold** and `code`~ Hello bold and code
@sql_helpers
sql_in_list~'IN ('+', '.join("'"+x+"'" for x in w)+')'~'IN ('+w.map(x=>"'"+x+"'").join(', ')+')'~A1 B2 C3~IN ('A1', 'B2', 'C3')
placeholders~', '.join(['?']*len(w))~w.map(()=>'?').join(', ')~a b c d~?, ?, ?, ?
limit_offset~'LIMIT %d OFFSET %d' % (a[1], (a[0]-1)*a[1])~'LIMIT '+a[1]+' OFFSET '+(a[0]-1)*a[1]~3 20~LIMIT 20 OFFSET 40
snake_columns~', '.join(re.sub(r'\W+','_',x.strip().lower()) for x in s.split(','))~s.split(',').map(x=>x.trim().toLowerCase().replace(/\W+/g,'_')).join(', ')~Item Code, Qty On Hand~item_code, qty_on_hand
escape_sql~s.replace("'","''")~s.replace(/'/g,"''")~O'Brien's~O''Brien''s
@hash_tools
djb2~__import__('functools').reduce(lambda h,c: (h*33+ord(c))&0xffffffff, s, 5381)~[...s].reduce((h,c)=>(h*33+c.charCodeAt(0))>>>0,5381)~hello~261238937
fnv1a_32~__import__('functools').reduce(lambda h,c: ((h^ord(c))*16777619)&0xffffffff, s, 2166136261)~[...s].reduce((h,c)=>Math.imul(h^c.charCodeAt(0),16777619)>>>0,2166136261)~hello~1335831723
crc32~__import__('zlib').crc32(s.encode())~((t)=>{let crc=-1;for(let i=0;i<t.length;i++){crc^=t.charCodeAt(i);for(let k=0;k<8;k++)crc=(crc>>>1)^(0xEDB88320&-(crc&1));}return (crc^-1)>>>0;})(s)~hello~907060870
adler32~__import__('zlib').adler32(s.encode())~((t)=>{let x=1,y=0;for(const ch of t){x=(x+ch.charCodeAt(0))%65521;y=(y+x)%65521;}return y*65536+x;})(s)~hello~103547413
byte_sum~sum(s.encode())~[...s].reduce((p,c)=>p+c.charCodeAt(0),0)~hello~532
@network_math
cidr_hosts~2**(32-int(a[0]))-2~2**(32-a[0])-2~26~62
prefix_to_mask~(lambda m: '.'.join(str(m>>sh&255) for sh in (24,16,8,0)))((0xffffffff<<(32-int(a[0])))&0xffffffff)~((m)=>[24,16,8,0].map(sh=>Math.floor(m/2**sh)%256).join('.'))(Math.floor(0xffffffff/2**(32-a[0]))*2**(32-a[0]))~26~255.255.255.192
subnets_count~2**(int(a[1])-int(a[0]))~2**(a[1]-a[0])~24 27~8
goodput_pct~a[0]/(a[0]+a[1])*100~a[0]/(a[0]+a[1])*100~1460 40~97.333333
fiber_latency_ms~a[0]/200~a[0]/200~1300~6.5
packets_needed~math.ceil(a[0]/a[1])~Math.ceil(a[0]/a[1])~1000000 1460~685
@property_math
price_per_sqft~a[0]/a[1]~a[0]/a[1]~4500000 900~5000
rental_yield_pct~a[0]*12/a[1]*100~a[0]*12/a[1]*100~18000 5000000~4.32
cap_rate_pct~(a[0]-a[1])/a[2]*100~(a[0]-a[1])/a[2]*100~600000 150000 7500000~6
affordable_emi~a[0]*a[1]/100~a[0]*a[1]/100~80000 40~32000
max_loan_for_emi~a[0]*(1-(1+a[1]/1200)**(0-a[2]))/(a[1]/1200)~a[0]*(1-(1+a[1]/1200)**(0-a[2]))/(a[1]/1200)~30000 9 240~3334348.620814
stamp_duty~a[0]*a[1]/100~a[0]*a[1]/100~5000000 6~300000
@vehicle_math
fuel_cost_per_km~a[0]/a[1]~a[0]/a[1]~105 15~7
engine_cc~math.pi/4*a[0]**2*a[1]*a[2]/1000~Math.PI/4*a[0]**2*a[1]*a[2]/1000~86 86 4~1998.228857
wheel_speed_kmh~a[0]*a[1]*60/1000~a[0]*a[1]*60/1000~800 2~96
braking_distance_m~(a[0]/3.6)**2/(2*a[1]*9.80665)~(a[0]/3.6)**2/(2*a[1]*9.80665)~60 0.7~20.232465
fuel_range_km~a[0]*a[1]~a[0]*a[1]~40 15~600
@study_math
cgpa_to_pct~a[0]*9.5~a[0]*9.5~8.4~79.8
weighted_average~sum(a[i]*a[i+1] for i in range(0,len(a)-1,2))/sum(a[1::2])~sum(a.filter((_,i)=>i%2===0).map((x,j)=>x*a[2*j+1]))/sum(a.filter((_,i)=>i%2===1))~80 3 90 4 70 2~82.222222
percentile_rank~(sum(1 for x in a[1:] if x<a[0])+0.5*sum(1 for x in a[1:] if x==a[0]))/len(a[1:])*100~(a.slice(1).filter(x=>x<a[0]).length+0.5*a.slice(1).filter(x=>x===a[0]).length)/a.slice(1).length*100~70 50 60 70 80 90~50
grade_letter~'A' if a[0]>=90 else ('B' if a[0]>=80 else ('C' if a[0]>=70 else ('D' if a[0]>=60 else 'F')))~a[0]>=90?'A':(a[0]>=80?'B':(a[0]>=70?'C':(a[0]>=60?'D':'F')))~83~B
@farm_math
growing_degree_days~max(0,(a[0]+a[1])/2-a[2])~Math.max(0,(a[0]+a[1])/2-a[2])~32 20 10~16
urea_kg_for_nitrogen~a[0]/0.46~a[0]/0.46~60~130.434783
feed_conversion_ratio~a[0]/a[1]~a[0]/a[1]~3500 2112~1.657197
daily_water_l~a[0]*a[1]~a[0]*a[1]~25 80~2000
harvest_loss_pct~(a[0]-a[1])/a[0]*100~(a[0]-a[1])/a[0]*100~54 49~9.259259
@cricket_lab
run_rate~a[0]/a[1]~a[0]/a[1]~156 20~7.8
required_run_rate~(a[0]-a[1])/a[2]~(a[0]-a[1])/a[2]~180 96 10~8.4
strike_rate~a[0]/a[1]*100~a[0]/a[1]*100~62 41~151.219512
bowling_average~a[0]/a[1]~a[0]/a[1]~210 7~30
economy_rate~a[0]/(a[1]/6)~a[0]/(a[1]/6)~38 27~8.444444
overs_to_balls~int(a[0])*6+round((a[0]-int(a[0]))*10)~Math.trunc(a[0])*6+Math.round((a[0]-Math.trunc(a[0]))*10)~4.3~27
@kitchen_lab
c_to_f~a[0]*9/5+32~a[0]*9/5+32~180~356
f_to_c~(a[0]-32)*5/9~(a[0]-32)*5/9~350~176.666667
flour_cups~a[0]/125~a[0]/125~500~4
scale_amount~a[0]*a[2]/a[1]~a[0]*a[2]/a[1]~250 4 10~625
@inventory_math
eoq~math.sqrt(2*a[0]*a[1]/a[2])~Math.sqrt(2*a[0]*a[1]/a[2])~12000 500 20~774.596669
orders_per_year~a[0]/math.sqrt(2*a[0]*a[1]/a[2])~a[0]/Math.sqrt(2*a[0]*a[1]/a[2])~12000 500 20~15.491933
total_annual_cost~math.sqrt(2*a[0]*a[1]*a[2])~Math.sqrt(2*a[0]*a[1]*a[2])~12000 500 20~15491.933385
cycle_days~365*math.sqrt(2*a[0]*a[1]/a[2])/a[0]~365*Math.sqrt(2*a[0]*a[1]/a[2])/a[0]~12000 500 20~23.560649
abc_cum_share~' '.join(n(round(sum(sorted(a,reverse=True)[:i+1])/sum(a)*100,2)) for i in range(len(a)))~[...a].sort((x,y)=>y-x).map((_,i)=>n(Math.round(sum([...a].sort((x,y)=>y-x).slice(0,i+1))/sum(a)*10000)/100)).join(' ')~500 120 80 50 30 20~62.5 77.5 87.5 93.75 97.5 100
days_sales_inventory~a[0]/a[1]*365~a[0]/a[1]*365~125000 500000~91.25
@trading_math
kelly_pct~(a[0]*a[1]-(1-a[0]))/a[1]*100~(a[0]*a[1]-(1-a[0]))/a[1]*100~0.55 1~10
max_drawdown_pct~max((max(a[:i+1])-x)/max(a[:i+1]) for i,x in enumerate(a))*100~Math.max(...a.map((x,i)=>(Math.max(...a.slice(0,i+1))-x)/Math.max(...a.slice(0,i+1))))*100~100 120 90 130 110 140~25
breakeven_win_rate_pct~1/(1+a[0])*100~1/(1+a[0])*100~2~33.333333
position_size~a[0]*a[1]/100/abs(a[2]-a[3])~a[0]*a[1]/100/Math.abs(a[2]-a[3])~200000 1 500 480~100
expectancy~a[0]*a[1]-(1-a[0])*a[2]~a[0]*a[1]-(1-a[0])*a[2]~0.4 3 1~0.6
margin_of_safety_pct~(a[0]-a[1])/a[0]*100~(a[0]-a[1])/a[0]*100~150 105~30
@csv_tools
csv_columns~len(L[0].split(','))~L[0].split(',').length~id,name,qty\n1,rice,10~3
csv_data_rows~len([l for l in L[1:] if l.strip()])~L.slice(1).filter(l=>l.trim()).length~id,name,qty\n1,rice,10\n2,dal,5~2
csv_to_pipe~'\n'.join(l.replace(',',' | ') for l in L)~L.map(l=>l.replace(/,/g,' | ')).join('\n')~id,name\n1,rice~id | name\n1 | rice
"""

ADV_PY = r'''
import base64
import datetime
import math
import re

_T = {}
DAYS = 'Monday Tuesday Wednesday Thursday Friday Saturday Sunday'.split()
NATO = 'Alfa Bravo Charlie Delta Echo Foxtrot Golf Hotel India Juliett Kilo Lima Mike November Oscar Papa Quebec Romeo Sierra Tango Uniform Victor Whiskey Xray Yankee Zulu'.split()
MORSE = dict(zip('ABCDEFGHIJKLMNOPQRSTUVWXYZ', '.- -... -.-. -.. . ..-. --. .... .. .--- -.- .-.. -- -. --- .--. --.- .-. ... - ..- ...- .-- -..- -.-- --..'.split()))
UNMORSE = {v: k for k, v in MORSE.items()}
_R = ((1000, 'M'), (900, 'CM'), (500, 'D'), (400, 'CD'), (100, 'C'), (90, 'XC'), (50, 'L'), (40, 'XL'), (10, 'X'), (9, 'IX'), (5, 'V'), (4, 'IV'), (1, 'I'))


def n(x):
    if isinstance(x, float):
        x = round(x, 6)
        if x == int(x):
            x = int(x)
    return str(x)


def roman(v):
    out = ''
    for k, t in _R:
        while k <= v <= 3999 * 2:
            out, v = out + t, v - k
    return out


def unroman(t):
    vals = [dict(I=1, V=5, X=10, L=50, C=100, D=500, M=1000)[c] for c in t.strip().upper()]
    return sum(-v if v < max(vals[i + 1:], default=0) else v for i, v in enumerate(vals))


def fib(k):
    out, x, y = [], 0, 1
    for _ in range(k):
        out.append(x)
        x, y = y, x + y
    return out


def collatz(v):
    out = [v]
    while v > 1 and len(out) < 1000:
        v = v // 2 if v % 2 == 0 else 3 * v + 1
        out.append(v)
    return out


def shift(t, k):
    return ''.join(chr((ord(c) - b + k) % 26 + b) if (b := 65 if 'A' <= c <= 'Z' else 97 if 'a' <= c <= 'z' else 0) else c for c in t)


def d(t):
    return [int(c) for c in t if c in '0123456789']


def luhn(t):
    v = d(t)[::-1]
    return len(v) > 1 and sum(x if i % 2 == 0 else (x * 2 - 9 if x > 4 else x * 2) for i, x in enumerate(v)) % 10 == 0


def balanced(t):
    stack = []
    for c in t:
        if c in '([{':
            stack.append(c)
        elif c in ')]}':
            if not stack or stack.pop() != '([{'[')]}'.index(c)]:
                return False
    return not stack


def date(t):
    return datetime.date.fromisoformat(t.strip())


def lev(x, y):
    row = list(range(len(y) + 1))
    for i, c in enumerate(x, 1):
        new = [i]
        for j, e in enumerate(y, 1):
            new.append(min(new[-1] + 1, row[j] + 1, row[j - 1] + (c != e)))
        row = new
    return row[-1]


def transform(kind, s):
    a = [float(x) for x in re.findall(r'(?<![\d-])-?\d+(?:\.\d+)?(?:e\d+)?|\d+(?:\.\d+)?(?:e\d+)?', s)]
    a = [int(x) if x == int(x) else x for x in a]
    return n(_T[kind](s, a, s.split(), s.split('\n')))


def kinds():
    return sorted(_T)
'''

ADV_JS = r"""
var T={},inp=$('in'),out=$('out'),err=$('err'),kind=$('kind');
var DAYS='Monday Tuesday Wednesday Thursday Friday Saturday Sunday'.split(' ');
var NATO='Alfa Bravo Charlie Delta Echo Foxtrot Golf Hotel India Juliett Kilo Lima Mike November Oscar Papa Quebec Romeo Sierra Tango Uniform Victor Whiskey Xray Yankee Zulu'.split(' ');
var MORSE={},UNMORSE={};'.- -... -.-. -.. . ..-. --. .... .. .--- -.- .-.. -- -. --- .--. --.- .-. ... - ..- ...- .-- -..- -.-- --..'.split(' ').forEach((m,i)=>{var c=String.fromCharCode(65+i);MORSE[c]=m;UNMORSE[m]=c;});
var RM=[[1000,'M'],[900,'CM'],[500,'D'],[400,'CD'],[100,'C'],[90,'XC'],[50,'L'],[40,'XL'],[10,'X'],[9,'IX'],[5,'V'],[4,'IV'],[1,'I']];
const n=x=>typeof x==='number'?String(Math.round(x*1e6)/1e6):String(x);
const sum=v=>v.reduce((p,x)=>p+x,0),srt=v=>[...v].sort((x,y)=>x-y),uniq=v=>[...new Set(v)];
const rng=(l,h)=>Array.from({length:Math.max(0,Math.floor(h)-l+1)},(_,i)=>l+i);
const gcd=(x,y)=>y?gcd(y,x%y):x,fact=k=>rng(2,Math.min(k,170)).reduce((p,x)=>p*x,1);
const isPrime=i=>rng(2,Math.sqrt(i)).every(q=>i%q);
const words=t=>t.split(/\s+/).filter(Boolean),cap=x=>x.charAt(0).toUpperCase()+x.slice(1).toLowerCase(),cnt=(v,x)=>v.filter(y=>y===x).length;
const roman=v=>{let o='';for(const[k,t]of RM)while(k<=v&&v<=7998){o+=t;v-=k;}return o;};
const unroman=t=>{const v=[...t.trim().toUpperCase()].map(c=>({I:1,V:5,X:10,L:50,C:100,D:500,M:1000})[c]);return sum(v.map((x,i)=>x<Math.max(0,...v.slice(i+1))?-x:x));};
const fib=k=>{const o=[];let x=0,y=1;for(let i=0;i<k;i++){o.push(x);[x,y]=[y,x+y];}return o;};
const collatz=v=>{const o=[v];while(v>1&&o.length<1000){v=v%2?3*v+1:v/2;o.push(v);}return o;};
const shift=(t,k)=>t.replace(/[a-z]/gi,c=>{const b=c<='Z'?65:97;return String.fromCharCode((c.charCodeAt(0)-b+k)%26+b);});
const d=t=>(t.match(/[0-9]/g)||[]).map(Number);
const luhn=t=>{const v=d(t).reverse();return v.length>1&&sum(v.map((x,i)=>i%2?(x>4?x*2-9:x*2):x))%10===0;};
const balanced=t=>{const k=[];for(const c of t){if('([{'.includes(c))k.push(c);else if(')]}'.includes(c)&&k.pop()!=='([{'[')]}'.indexOf(c)])return false;}return !k.length;};
const date=t=>new Date(t.trim()+'T00:00:00Z');
const lev=(x,y)=>{let row=rng(0,y.length);[...x].forEach((c,i)=>{const nw=[i+1];[...y].forEach((e,j)=>nw.push(Math.min(nw[j]+1,row[j+1]+1,row[j]+(c!==e))));row=nw;});return row[y.length];};
const run1=(k,s)=>n(T[k](s,(s.match(/(?<![\d-])-?\d+(?:\.\d+)?(?:e\d+)?|\d+(?:\.\d+)?(?:e\d+)?/g)||[]).map(Number),words(s),s.split('\n')));
function apply(){err.textContent='';out.value='';try{var r=run1(kind.value,inp.value);if(/NaN|undefined|Infinity/.test(r))throw new Error('Check the input');out.value=r;}catch(e){err.textContent=String(e.message||e);}}
addBtn('Apply',apply);
"""

ADV_TAIL = r"""
Object.keys(T).forEach(k=>{var o=document.createElement('option');o.value=k;o.textContent=k;kind.appendChild(o);});
kind.onchange=function(){inp.value=SAMPLE[kind.value];apply();};
kind.onchange();
"""


def plugin_adv() -> str:
    out = []
    if PLUGINS.is_dir():
        for f in sorted(PLUGINS.glob("*.adv")):
            try:
                out.append(f.read_text(encoding="utf-8").strip())
            except OSError:
                pass
    return "\n".join(out)


def parse_adv() -> dict:
    groups, cur = {}, None
    for line in (ADV.strip() + "\n" + ADV2.strip() + "\n" + ADV3.strip() + "\n" + plugin_adv()).split("\n"):
        line = line.rstrip("\r")
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        if line.startswith("@"):
            cur = groups.setdefault(line[1:], [])
            continue
        name, py, js, sample, want = line.split("~")
        cur.append((name, py, js, sample.replace("\\n", "\n"), want.replace("\\n", "\n")))
    return groups


def adv_builder(species: str, ops: list):
    title = species.replace("_", " ").title()

    def build(p):
        feats = [feat(name,
                      py="_T[%r] = lambda s, a, w, L: %s" % (name, py),
                      test="assert transform(%r, %r) == %r" % (name, sample, want),
                      bench="transform(%r, %r)" % (name, sample),
                      js="T[%s]=(s,a,w,L)=>%s;SAMPLE[%s]=%s;" % (json.dumps(name), js, json.dumps(name), json.dumps(sample)))
                 for name, py, js, sample, want in ops]
        return dict(
            title=title, desc="%s tools that run entirely in your browser." % title,
            py=ADV_PY, test="assert kinds() == sorted(_T)", bench="",
            html=('<label>Operation <select id="kind"></select></label>\n<textarea id="in" aria-label="Input"></textarea>\n'
                  '<div class="row" id="btns"></div>\n<textarea id="out" readonly aria-label="Output"></textarea>\n'
                  '<div id="err" class="err" role="alert"></div>'),
            js=ADV_JS + "var SAMPLE={};", tail=ADV_TAIL, feats=feats)
    return build


SPECIES_NAMES = ("unit_converter", "calculator", "json_formatter", "encoder", "text_tools", "color_converter")
BUILDERS = (sp_unit, sp_calc, sp_json, sp_enc, sp_text, sp_color)
for _name, _ops in parse_adv().items():
    SPECIES_NAMES += (_name,)
    BUILDERS += (adv_builder(_name, _ops),)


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

# one converter species per unit domain
def unit_species(domain: str, units: dict):
    base = next((u for u, f in units.items() if f == 1.0), next(iter(units)))
    others = [u for u in units if u != base][:12]

    def build(p):
        spec = sp_unit(p)
        spec.update(title=domain + " Lab", desc="Convert %s units in your browser." % domain.lower())
        spec["py"] += "\nCATS[%r] = {%r: %r}\n" % (domain, base, units[base])
        spec["js"] = spec["js"].replace("toFixed(DEC)", "toPrecision(12)") + "CATS[%s]=%s;" % (
            json.dumps(domain), json.dumps({base: units[base]}))
        spec["feats"] = [feat(u, py="CATS[%r][%r] = %r" % (domain, u, units[u]),
                              test="assert abs(convert(%r, convert(%r, 3.5, %r, %r), %r, %r) - 3.5) < 1e-9" % (
                                  domain, domain, base, u, u, base),
                              bench="convert(%r, 12.5, %r, %r)" % (domain, base, u),
                              js="CATS[%s][%s]=%r;" % (json.dumps(domain), json.dumps(u), units[u]))
                         for u in others]
        return spec
    return build


for _name, _units in DOMAINS.items():
    SPECIES_NAMES += ("units_" + _name.lower().replace(" ", "_"),)
    BUILDERS += (unit_species(_name, _units),)

# --------------------------------------------------------------------------- engineering species
ENG = {'pcb_trace': ['PCB Trace Designer', 'IPC-2221 trace width, resistance and losses.', [('I', 'Current A', 2), ('dT', 'Temp rise C', 10), ('oz', 'Copper oz', 1), ('L', 'Length mm', 100), ('W', 'Your width mm', 1)], 'def width(I, dT, oz, k):\n    return (I / (k * dT ** 0.44)) ** (1 / 0.725) / (1.378 * oz) * 0.0254\ndef res(L, W, oz):\n    return 1.724e-8 * (L / 1000) / (W / 1000 * oz * 35e-6)', 'const width=(I,dT,oz,k)=>Math.pow(I/(k*Math.pow(dT,0.44)),1/0.725)/(1.378*oz)*0.0254,res=(L,W,oz)=>1.724e-8*(L/1000)/(W/1000*oz*35e-6);', [['external_width_mm', 'width(I, dT, oz, 0.048)', 'width(I,dT,oz,0.048)', '0.7814'], ['internal_width_mm', 'width(I, dT, oz, 0.024)', 'width(I,dT,oz,0.024)', '2.0328'], ['resistance_mohm', 'res(L, W, oz) * 1000', 'res(L,W,oz)*1000', '49.2571'], ['voltage_drop_mv', 'I * res(L, W, oz) * 1000', 'I*res(L,W,oz)*1000', '98.5143'], ['power_loss_mw', 'I ** 2 * res(L, W, oz) * 1000', 'I**2*res(L,W,oz)*1000', '197.0286'], ['max_current_a', '0.048 * dT ** 0.44 * (W / 0.0254 * 1.378 * oz) ** 0.725', '0.048*Math.pow(dT,0.44)*Math.pow(W/0.0254*1.378*oz,0.725)', '2.3916']]], 'battery_pack': ['Battery Pack Designer', 'Series/parallel pack voltage, energy, sag and heat.', [('s', 'Cells in series', 13), ('p', 'Parallel', 4), ('v', 'Cell V', 3.6), ('ah', 'Cell Ah', 3), ('r', 'Cell mOhm', 30), ('load', 'Load A', 10)], '', '', [['pack_voltage', 's * v', 's*v', '46.8'], ['capacity_ah', 'p * ah', 'p*ah', '12'], ['energy_wh', 's * v * p * ah', 's*v*p*ah', '561.6'], ['runtime_min_80dod', 'p * ah * 0.8 / load * 60', 'p*ah*0.8/load*60', '57.6'], ['pack_resistance_mohm', 'r * s / p', 'r*s/p', '97.5'], ['voltage_sag', 'load * r * s / p / 1000', 'load*r*s/p/1000', '0.975'], ['heat_w', 'load ** 2 * r * s / p / 1000', 'load**2*r*s/p/1000', '9.75'], ['c_rate', 'load / (p * ah)', 'load/(p*ah)', '0.8333']]], 'solar_string': ['Solar String Sizer', 'PV string limits across cold and hot weather.', [('voc', 'Module Voc', 40), ('vmp', 'Module Vmp', 33), ('isc', 'Module Isc', 10), ('wp', 'Module W', 400), ('tc', 'Temp coeff %/C', -0.3), ('tmin', 'Min cell C', -5), ('tmax', 'Max cell C', 70), ('vmax', 'Inverter max V', 600), ('vlow', 'MPPT min V', 200), ('mods', 'Modules per string', 10), ('strings', 'Strings', 2)], '', '', [['cold_voc', 'voc * (1 + tc / 100 * (tmin - 25))', 'voc*(1+tc/100*(tmin-25))', '43.6'], ['max_modules', 'math.floor(vmax / (voc * (1 + tc / 100 * (tmin - 25))))', 'Math.floor(vmax/(voc*(1+tc/100*(tmin-25))))', '13'], ['min_modules', 'math.ceil(vlow / (vmp * (1 + tc / 100 * (tmax - 25))))', 'Math.ceil(vlow/(vmp*(1+tc/100*(tmax-25))))', '8'], ['hot_string_vmp', 'mods * vmp * (1 + tc / 100 * (tmax - 25))', 'mods*vmp*(1+tc/100*(tmax-25))', '285.45'], ['design_current_a', 'isc * strings * 1.25', 'isc*strings*1.25', '25'], ['array_kw', 'wp * mods * strings / 1000', 'wp*mods*strings/1000', '8']]], 'coldchain_hold': ['Coldchain Hold Time', 'Ice/PCM hold time and heat leak for insulated boxes.', [('ua', 'Box leak W/K', 0.5), ('amb', 'Ambient C', 30), ('box', 'Inside C', 5), ('kg', 'PCM kg', 4), ('latent', 'Latent kJ/kg', 334), ('hours', 'Trip hours', 48)], '', '', [['heat_leak_w', 'ua * (amb - box)', 'ua*(amb-box)', '12.5'], ['hold_hours', 'kg * latent * 1000 / (ua * (amb - box)) / 3600', 'kg*latent*1000/(ua*(amb-box))/3600', '29.6889'], ['pcm_needed_kg', 'ua * (amb - box) * hours * 3600 / (latent * 1000)', 'ua*(amb-box)*hours*3600/(latent*1000)', '6.4671'], ['pcm_with_25pct_margin', '1.25 * ua * (amb - box) * hours * 3600 / (latent * 1000)', '1.25*ua*(amb-box)*hours*3600/(latent*1000)', '8.0838'], ['max_box_leak_w_per_k', 'kg * latent * 1000 / ((amb - box) * hours * 3600)', 'kg*latent*1000/((amb-box)*hours*3600)', '0.3093'], ['trip_heat_wh', 'ua * (amb - box) * hours', 'ua*(amb-box)*hours', '600']]], 'graphql_cost': ['GraphQL Query Analyzer', 'Depth, fields and estimated cost of a query.', [('q', 'Query', 'query { users(first: 10) { id posts(first: 5) { title } } }'), ('limit', 'Cost limit', 100)], 'def scan(q):\n    toks = re.findall(r\'\\.\\.\\.|[A-Za-z_]\\w*|\\d+|\\S\', re.sub(r\'"(\\\\.|[^"\\\\])*"|#[^\\n]*\', \' \', q))\n    stack, paren, pend, depth, fields, cost = [1], 0, 1, 0, 0, 0\n    for i, t in enumerate(toks):\n        prev, nxt = toks[i - 1] if i else \'\', toks[i + 1] if i + 1 < len(toks) else \'\'\n        if t == \'(\':\n            paren += 1\n        elif t == \')\':\n            paren -= 1\n        elif paren:\n            if t in (\'first\', \'last\', \'limit\') and i + 2 < len(toks) and toks[i + 2].isdigit():\n                pend = int(toks[i + 2])\n        elif t == \'{\':\n            stack.append(stack[-1] * pend)\n            pend, depth = 1, max(depth, len(stack) - 1)\n        elif t == \'}\' and len(stack) > 1:\n            stack.pop()\n        elif len(stack) > 1 and (t[0].isalpha() or t[0] == \'_\') and nxt != \':\' and prev not in (\'...\', \'@\', \'on\') and t != \'on\':\n            fields += 1\n            cost += stack[-1]\n    return depth, fields, cost', 'const scan=q=>{const k=q.replace(/"(\\\\.|[^"\\\\])*"|#[^\\n]*/g,\' \').match(/\\.\\.\\.|[A-Za-z_]\\w*|\\d+|\\S/g)||[];const st=[1];let pa=0,pend=1,depth=0,f=0,c=0;\nk.forEach((t,i)=>{const prev=k[i-1]||\'\',nxt=k[i+1]||\'\';if(t===\'(\')pa++;else if(t===\')\')pa--;else if(pa){if([\'first\',\'last\',\'limit\'].includes(t)&&/^\\d+$/.test(k[i+2]||\'\'))pend=+k[i+2];}\nelse if(t===\'{\'){st.push(st[st.length-1]*pend);pend=1;depth=Math.max(depth,st.length-1);}else if(t===\'}\'&&st.length>1)st.pop();\nelse if(st.length>1&&/^[A-Za-z_]/.test(t)&&nxt!==\':\'&&![\'...\',\'@\',\'on\'].includes(prev)&&t!==\'on\'){f++;c+=st[st.length-1];}});return[depth,f,c];};', [['depth', 'scan(q)[0]', 'scan(q)[0]', '3'], ['field_count', 'scan(q)[1]', 'scan(q)[1]', '4'], ['estimated_cost', 'scan(q)[2]', 'scan(q)[2]', '71'], ['verdict', "'allow' if scan(q)[2] <= limit else 'reject'", "scan(q)[2]<=limit?'allow':'reject'", 'allow'], ['braces', "'balanced' if q.count('{') == q.count('}') else 'unbalanced'", "q.split('{').length===q.split('}').length?'balanced':'unbalanced'", 'balanced'], ['fragment_spreads', "len(re.findall(r'\\.\\.\\.\\s*(?!on\\b)\\w+', q))", '(q.match(/\\.\\.\\.\\s*(?!on\\b)\\w+/g)||[]).length', '0']]], 'loan_planner': ['Loan Planner', 'Loan Planner with live calculations in your browser.', [('principal', 'Principal', 500000), ('rate_pct', 'Rate pct', 10), ('months', 'Months', 60), ('extra', 'Extra', 2000)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['monthly_emi', 'principal*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-months))', 'principal*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-months))', '10623.5224'], ['total_paid', 'months*principal*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-months))', 'months*principal*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-months))', '637411.3413'], ['total_interest', 'months*principal*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-months))-principal', 'months*principal*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-months))-principal', '137411.3413'], ['first_month_interest', 'principal*rate_pct/1200', 'principal*rate_pct/1200', '4166.6667'], ['first_month_principal', 'principal*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-months))-principal*rate_pct/1200', 'principal*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-months))-principal*rate_pct/1200', '6456.8557'], ['months_with_extra', 'ceil(0-log(1-principal*rate_pct/1200/(principal*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-months))+extra))/log(1+rate_pct/1200))', 'ceil(0-log(1-principal*rate_pct/1200/(principal*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-months))+extra))/log(1+rate_pct/1200))', '49']]], 'sip_goal': ['SIP Goal Planner', 'SIP Goal Planner with live calculations in your browser.', [('monthly', 'Monthly', 5000), ('return_pct', 'Return pct', 12), ('years', 'Years', 10), ('inflation_pct', 'Inflation pct', 6), ('goal', 'Goal', 2000000)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['invested', 'monthly*years*12', 'monthly*years*12', '600000'], ['future_value', 'monthly*((1+return_pct/1200)**(years*12)-1)/(return_pct/1200)*(1+return_pct/1200)', 'monthly*((1+return_pct/1200)**(years*12)-1)/(return_pct/1200)*(1+return_pct/1200)', '1161695.3818'], ['gain', 'monthly*((1+return_pct/1200)**(years*12)-1)/(return_pct/1200)*(1+return_pct/1200)-monthly*years*12', 'monthly*((1+return_pct/1200)**(years*12)-1)/(return_pct/1200)*(1+return_pct/1200)-monthly*years*12', '561695.3818'], ['todays_value', 'monthly*((1+return_pct/1200)**(years*12)-1)/(return_pct/1200)*(1+return_pct/1200)/(1+inflation_pct/100)**years', 'monthly*((1+return_pct/1200)**(years*12)-1)/(return_pct/1200)*(1+return_pct/1200)/(1+inflation_pct/100)**years', '648684.6335'], ['sip_needed', 'goal/(((1+return_pct/1200)**(years*12)-1)/(return_pct/1200)*(1+return_pct/1200))', 'goal/(((1+return_pct/1200)**(years*12)-1)/(return_pct/1200)*(1+return_pct/1200))', '8608.1086'], ['goal_after_inflation', 'goal*(1+inflation_pct/100)**years', 'goal*(1+inflation_pct/100)**years', '3581695.3931']]], 'break_even': ['Break-even Analyzer', 'Break-even Analyzer with live calculations in your browser.', [('fixed', 'Fixed', 100000), ('price', 'Price', 250), ('unit_cost', 'Unit cost', 150), ('units', 'Units', 1500), ('target', 'Target', 50000)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['contribution', 'price-unit_cost', 'price-unit_cost', '100'], ['break_even_units', 'ceil(fixed/(price-unit_cost))', 'ceil(fixed/(price-unit_cost))', '1000'], ['break_even_revenue', 'fixed/(price-unit_cost)*price', 'fixed/(price-unit_cost)*price', '250000'], ['profit', 'units*(price-unit_cost)-fixed', 'units*(price-unit_cost)-fixed', '50000'], ['units_for_target', 'ceil((fixed+target)/(price-unit_cost))', 'ceil((fixed+target)/(price-unit_cost))', '1500'], ['safety_margin_pct', '(units-fixed/(price-unit_cost))/units*100', '(units-fixed/(price-unit_cost))/units*100', '33.3333']]], 'beam_load': ['Beam Load Calculator', 'Beam Load Calculator with live calculations in your browser.', [('load_n', 'Load n', 1000), ('span_m', 'Span m', 3), ('e_gpa', 'E gpa', 200), ('width_mm', 'Width mm', 50), ('height_mm', 'Height mm', 100)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['inertia_mm4', 'width_mm*height_mm**3/12', 'width_mm*height_mm**3/12', '4166666.6667'], ['max_moment_nm', 'load_n*span_m/4', 'load_n*span_m/4', '750'], ['bending_stress_mpa', 'load_n*span_m/4*1000*(height_mm/2)/(width_mm*height_mm**3/12)', 'load_n*span_m/4*1000*(height_mm/2)/(width_mm*height_mm**3/12)', '9'], ['deflection_mm', 'load_n*(span_m*1000)**3/(48*e_gpa*1000*width_mm*height_mm**3/12)', 'load_n*(span_m*1000)**3/(48*e_gpa*1000*width_mm*height_mm**3/12)', '0.675'], ['reaction_n', 'load_n/2', 'load_n/2', '500'], ['span_over_deflection', 'span_m*1000/(load_n*(span_m*1000)**3/(48*e_gpa*1000*width_mm*height_mm**3/12))', 'span_m*1000/(load_n*(span_m*1000)**3/(48*e_gpa*1000*width_mm*height_mm**3/12))', '4444.4444']]], 'gear_drive': ['Gear Drive Designer', 'Gear Drive Designer with live calculations in your browser.', [('driver_teeth', 'Driver teeth', 20), ('driven_teeth', 'Driven teeth', 60), ('rpm', 'Rpm', 1500), ('torque_nm', 'Torque nm', 10), ('efficiency_pct', 'Efficiency pct', 95), ('module_mm', 'Module mm', 2)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['ratio', 'driven_teeth/driver_teeth', 'driven_teeth/driver_teeth', '3'], ['output_rpm', 'rpm*driver_teeth/driven_teeth', 'rpm*driver_teeth/driven_teeth', '500'], ['output_torque_nm', 'torque_nm*driven_teeth/driver_teeth*efficiency_pct/100', 'torque_nm*driven_teeth/driver_teeth*efficiency_pct/100', '28.5'], ['input_power_w', 'torque_nm*rpm*2*pi/60', 'torque_nm*rpm*2*pi/60', '1570.7963'], ['centre_distance_mm', 'module_mm*(driver_teeth+driven_teeth)/2', 'module_mm*(driver_teeth+driven_teeth)/2', '80'], ['pitch_speed_ms', 'pi*module_mm*driver_teeth*rpm/60000', 'pi*module_mm*driver_teeth*rpm/60000', '3.1416']]], 'pump_sizer': ['Pump Sizer', 'Pump Sizer with live calculations in your browser.', [('flow_m3h', 'Flow m3h', 20), ('head_m', 'Head m', 30), ('density', 'Density', 1000), ('pump_eff', 'Pump eff', 70), ('motor_eff', 'Motor eff', 90), ('tariff', 'Tariff', 8)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['hydraulic_kw', 'density*9.80665*flow_m3h/3600*head_m/1000', 'density*9.80665*flow_m3h/3600*head_m/1000', '1.6344'], ['shaft_kw', 'density*9.80665*flow_m3h/3600*head_m/1000/(pump_eff/100)', 'density*9.80665*flow_m3h/3600*head_m/1000/(pump_eff/100)', '2.3349'], ['electric_kw', 'density*9.80665*flow_m3h/3600*head_m/1000/(pump_eff/100)/(motor_eff/100)', 'density*9.80665*flow_m3h/3600*head_m/1000/(pump_eff/100)/(motor_eff/100)', '2.5944'], ['daily_kwh_8h', '8*density*9.80665*flow_m3h/3600*head_m/1000/(pump_eff/100)/(motor_eff/100)', '8*density*9.80665*flow_m3h/3600*head_m/1000/(pump_eff/100)/(motor_eff/100)', '20.7548'], ['daily_cost', 'tariff*8*density*9.80665*flow_m3h/3600*head_m/1000/(pump_eff/100)/(motor_eff/100)', 'tariff*8*density*9.80665*flow_m3h/3600*head_m/1000/(pump_eff/100)/(motor_eff/100)', '166.0385'], ['pressure_bar', 'density*9.80665*head_m/100000', 'density*9.80665*head_m/100000', '2.942']]], 'hvac_load': ['Room AC Sizer', 'Room AC Sizer with live calculations in your browser.', [('length_m', 'Length m', 5), ('width_m', 'Width m', 4), ('height_m', 'Height m', 3), ('people', 'People', 3), ('appliance_w', 'Appliance w', 500), ('sun_factor', 'Sun factor', 1.1)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['area_m2', 'length_m*width_m', 'length_m*width_m', '20'], ['volume_m3', 'length_m*width_m*height_m', 'length_m*width_m*height_m', '60'], ['base_btu', 'length_m*width_m*600*sun_factor', 'length_m*width_m*600*sun_factor', '13200'], ['occupant_btu', 'max(0,people-2)*600', 'max(0,people-2)*600', '600'], ['total_btu', 'length_m*width_m*600*sun_factor+max(0,people-2)*600+appliance_w*3.412', 'length_m*width_m*600*sun_factor+max(0,people-2)*600+appliance_w*3.412', '15506'], ['tons', '(length_m*width_m*600*sun_factor+max(0,people-2)*600+appliance_w*3.412)/12000', '(length_m*width_m*600*sun_factor+max(0,people-2)*600+appliance_w*3.412)/12000', '1.2922']]], 'water_tank': ['Water Tank Planner', 'Water Tank Planner with live calculations in your browser.', [('diameter_m', 'Diameter m', 1.5), ('height_m', 'Height m', 2), ('people', 'People', 5), ('litres_per_person', 'Litres per person', 135), ('fill_lpm', 'Fill lpm', 40), ('fill_level_pct', 'Fill level pct', 60)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['capacity_l', 'pi*(diameter_m/2)**2*height_m*1000', 'pi*(diameter_m/2)**2*height_m*1000', '3534.2917'], ['current_l', 'pi*(diameter_m/2)**2*height_m*10*fill_level_pct', 'pi*(diameter_m/2)**2*height_m*10*fill_level_pct', '2120.575'], ['daily_use_l', 'people*litres_per_person', 'people*litres_per_person', '675'], ['days_left', 'pi*(diameter_m/2)**2*height_m*10*fill_level_pct/(people*litres_per_person)', 'pi*(diameter_m/2)**2*height_m*10*fill_level_pct/(people*litres_per_person)', '3.1416'], ['minutes_to_full', 'pi*(diameter_m/2)**2*height_m*10*(100-fill_level_pct)/fill_lpm', 'pi*(diameter_m/2)**2*height_m*10*(100-fill_level_pct)/fill_lpm', '35.3429'], ['base_pressure_kpa', 'height_m*fill_level_pct/100*9.80665', 'height_m*fill_level_pct/100*9.80665', '11.768']]], 'print_cost': ['3D Print Cost', '3D Print Cost with live calculations in your browser.', [('grams', 'Grams', 80), ('spool_price', 'Spool price', 1500), ('spool_g', 'Spool g', 1000), ('hours', 'Hours', 6), ('watts', 'Watts', 120), ('tariff', 'Tariff', 8), ('machine_per_hour', 'Machine per hour', 20), ('margin_pct', 'Margin pct', 40)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['material_cost', 'grams/spool_g*spool_price', 'grams/spool_g*spool_price', '120'], ['power_cost', 'hours*watts/1000*tariff', 'hours*watts/1000*tariff', '5.76'], ['machine_cost', 'hours*machine_per_hour', 'hours*machine_per_hour', '120'], ['total_cost', 'grams/spool_g*spool_price+hours*watts/1000*tariff+hours*machine_per_hour', 'grams/spool_g*spool_price+hours*watts/1000*tariff+hours*machine_per_hour', '245.76'], ['selling_price', '(grams/spool_g*spool_price+hours*watts/1000*tariff+hours*machine_per_hour)*(1+margin_pct/100)', '(grams/spool_g*spool_price+hours*watts/1000*tariff+hours*machine_per_hour)*(1+margin_pct/100)', '344.064'], ['prints_per_spool', 'floor(spool_g/grams)', 'floor(spool_g/grams)', '12']]], 'photo_depth': ['Depth of Field', 'Depth of Field with live calculations in your browser.', [('focal_mm', 'Focal mm', 50), ('aperture', 'Aperture', 2.8), ('subject_m', 'Subject m', 3), ('coc_mm', 'Coc mm', 0.03)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['hyperfocal_m', '(focal_mm**2/(aperture*coc_mm)+focal_mm)/1000', '(focal_mm**2/(aperture*coc_mm)+focal_mm)/1000', '29.8119'], ['near_limit_m', 'subject_m*(focal_mm**2/(aperture*coc_mm))/(focal_mm**2/(aperture*coc_mm)+(subject_m*1000-focal_mm))/1', 'subject_m*(focal_mm**2/(aperture*coc_mm))/(focal_mm**2/(aperture*coc_mm)+(subject_m*1000-focal_mm))/1', '2.7295'], ['far_limit_m', 'subject_m*(focal_mm**2/(aperture*coc_mm))/(focal_mm**2/(aperture*coc_mm)-(subject_m*1000-focal_mm))', 'subject_m*(focal_mm**2/(aperture*coc_mm))/(focal_mm**2/(aperture*coc_mm)-(subject_m*1000-focal_mm))', '3.3301'], ['total_depth_m', 'subject_m*(focal_mm**2/(aperture*coc_mm))/(focal_mm**2/(aperture*coc_mm)-(subject_m*1000-focal_mm))-subject_m*(focal_mm**2/(aperture*coc_mm))/(focal_mm**2/(aperture*coc_mm)+(subject_m*1000-focal_mm))', 'subject_m*(focal_mm**2/(aperture*coc_mm))/(focal_mm**2/(aperture*coc_mm)-(subject_m*1000-focal_mm))-subject_m*(focal_mm**2/(aperture*coc_mm))/(focal_mm**2/(aperture*coc_mm)+(subject_m*1000-focal_mm))', '0.6006'], ['crop_equivalent_mm', 'focal_mm*1.5', 'focal_mm*1.5', '75'], ['max_handheld_seconds', '1/focal_mm', '1/focal_mm', '0.02']]], 'video_storage': ['Video Storage Planner', 'Video Storage Planner with live calculations in your browser.', [('bitrate_mbps', 'Bitrate mbps', 8), ('cameras', 'Cameras', 4), ('hours_per_day', 'Hours per day', 24), ('days', 'Days', 30), ('disk_tb', 'Disk tb', 4), ('upload_mbps', 'Upload mbps', 20)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['gb_per_hour', 'bitrate_mbps*3600/8/1000', 'bitrate_mbps*3600/8/1000', '3.6'], ['gb_per_day', 'bitrate_mbps*0.45*cameras*hours_per_day', 'bitrate_mbps*0.45*cameras*hours_per_day', '345.6'], ['total_tb', 'bitrate_mbps*0.45*cameras*hours_per_day*days/1000', 'bitrate_mbps*0.45*cameras*hours_per_day*days/1000', '10.368'], ['days_on_disk', 'floor(disk_tb*1000/(bitrate_mbps*0.45*cameras*hours_per_day))', 'floor(disk_tb*1000/(bitrate_mbps*0.45*cameras*hours_per_day))', '11'], ['network_mbps', 'bitrate_mbps*cameras', 'bitrate_mbps*cameras', '32'], ['upload_one_hour_min', 'bitrate_mbps*60/upload_mbps', 'bitrate_mbps*60/upload_mbps', '24']]], 'api_capacity': ['API Capacity Planner', 'API Capacity Planner with live calculations in your browser.', [('rps', 'Rps', 500), ('latency_ms', 'Latency ms', 120), ('per_server', 'Per server', 80), ('payload_kb', 'Payload kb', 15), ('error_budget_pct', 'Error budget pct', 0.1), ('headroom_pct', 'Headroom pct', 30)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['concurrent', 'rps*latency_ms/1000', 'rps*latency_ms/1000', '60'], ['servers', 'ceil(rps*latency_ms/1000*(1+headroom_pct/100)/per_server)', 'ceil(rps*latency_ms/1000*(1+headroom_pct/100)/per_server)', '1'], ['requests_per_day', 'rps*86400', 'rps*86400', '43200000'], ['bandwidth_mbps', 'rps*payload_kb*8/1000', 'rps*payload_kb*8/1000', '60'], ['egress_gb_day', 'rps*86400*payload_kb/1000000', 'rps*86400*payload_kb/1000000', '648'], ['allowed_errors_day', 'rps*864*error_budget_pct', 'rps*864*error_budget_pct', '43200']]], 'password_entropy': ['Password Strength Math', 'Password Strength Math with live calculations in your browser.', [('length', 'Length', 12), ('charset', 'Charset', 72), ('guesses_per_sec', 'Guesses per sec', 10000000000), ('words', 'Words', 5), ('wordlist', 'Wordlist', 7776)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['entropy_bits', 'length*log(charset)/log(2)', 'length*log(charset)/log(2)', '74.0391'], ['combinations_log10', 'length*log10(charset)', 'length*log10(charset)', '22.288'], ['avg_crack_years', 'charset**length/2/guesses_per_sec/31557600', 'charset**length/2/guesses_per_sec/31557600', '30750.77'], ['passphrase_bits', 'words*log(wordlist)/log(2)', 'words*log(wordlist)/log(2)', '64.6241'], ['length_for_80_bits', 'ceil(80*log(2)/log(charset))', 'ceil(80*log(2)/log(charset))', '13'], ['passphrase_words_for_80', 'ceil(80*log(2)/log(wordlist))', 'ceil(80*log(2)/log(wordlist))', '7']]], 'exam_grade': ['Exam Grade Planner', 'Exam Grade Planner with live calculations in your browser.', [('midterm', 'Midterm', 62), ('mid_weight', 'Mid weight', 40), ('assignment', 'Assignment', 80), ('assign_weight', 'Assign weight', 20), ('target', 'Target', 75), ('expected_final', 'Expected final', 70)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['final_weight', '100-mid_weight-assign_weight', '100-mid_weight-assign_weight', '40'], ['secured', '(midterm*mid_weight+assignment*assign_weight)/100', '(midterm*mid_weight+assignment*assign_weight)/100', '40.8'], ['needed_in_final', '(target-(midterm*mid_weight+assignment*assign_weight)/100)/(100-mid_weight-assign_weight)*100', '(target-(midterm*mid_weight+assignment*assign_weight)/100)/(100-mid_weight-assign_weight)*100', '85.5'], ['projected', '(midterm*mid_weight+assignment*assign_weight+expected_final*(100-mid_weight-assign_weight))/100', '(midterm*mid_weight+assignment*assign_weight+expected_final*(100-mid_weight-assign_weight))/100', '68.8'], ['best_possible', '(midterm*mid_weight+assignment*assign_weight)/100+100-mid_weight-assign_weight', '(midterm*mid_weight+assignment*assign_weight)/100+100-mid_weight-assign_weight', '80.8'], ['gap', 'target-(midterm*mid_weight+assignment*assign_weight+expected_final*(100-mid_weight-assign_weight))/100', 'target-(midterm*mid_weight+assignment*assign_weight+expected_final*(100-mid_weight-assign_weight))/100', '6.2']]], 'poultry_feed': ['Poultry Farm Planner', 'Poultry Farm Planner with live calculations in your browser.', [('birds', 'Birds', 1000), ('feed_kg_per_bird', 'Feed kg per bird', 3.5), ('final_kg', 'Final kg', 2.2), ('mortality_pct', 'Mortality pct', 4), ('feed_price', 'Feed price', 45), ('sale_price', 'Sale price', 130), ('chick_price', 'Chick price', 40)], 'from math import ceil, floor, log, log10, pi', 'const {ceil,floor,log,log10,max}=Math,pi=Math.PI;', [['surviving', 'floor(birds*(1-mortality_pct/100))', 'floor(birds*(1-mortality_pct/100))', '960'], ['feed_total_kg', 'birds*feed_kg_per_bird', 'birds*feed_kg_per_bird', '3500'], ['meat_kg', 'floor(birds*(1-mortality_pct/100))*final_kg', 'floor(birds*(1-mortality_pct/100))*final_kg', '2112'], ['fcr', 'birds*feed_kg_per_bird/(floor(birds*(1-mortality_pct/100))*final_kg)', 'birds*feed_kg_per_bird/(floor(birds*(1-mortality_pct/100))*final_kg)', '1.6572'], ['cost', 'birds*feed_kg_per_bird*feed_price+birds*chick_price', 'birds*feed_kg_per_bird*feed_price+birds*chick_price', '197500'], ['profit', 'floor(birds*(1-mortality_pct/100))*final_kg*sale_price-birds*feed_kg_per_bird*feed_price-birds*chick_price', 'floor(birds*(1-mortality_pct/100))*final_kg*sale_price-birds*feed_kg_per_bird*feed_price-birds*chick_price', '77060']]], 'rent_vs_buy': ['Rent vs Buy', 'Rent vs Buy with live calculations in your browser.', [('price', 'Price', 5000000), ('down_pct', 'Down pct', 20), ('rate_pct', 'Rate pct', 9), ('years', 'Years', 20), ('rent', 'Rent', 15000), ('rent_rise_pct', 'Rent rise pct', 5)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['down_payment', 'price*down_pct/100', 'price*down_pct/100', '1000000'], ['loan', 'price*(1-down_pct/100)', 'price*(1-down_pct/100)', '4000000'], ['emi', 'price*(1-down_pct/100)*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-years*12))', 'price*(1-down_pct/100)*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-years*12))', '35989.0382'], ['total_buy', 'price*down_pct/100+years*12*price*(1-down_pct/100)*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-years*12))', 'price*down_pct/100+years*12*price*(1-down_pct/100)*(rate_pct/1200)/(1-(1+rate_pct/1200)**(0-years*12))', '9637369.1762'], ['total_rent', 'rent*12*((1+rent_rise_pct/100)**years-1)/(rent_rise_pct/100)', 'rent*12*((1+rent_rise_pct/100)**years-1)/(rent_rise_pct/100)', '5951871.7385'], ['rental_yield_pct', 'rent*12/price*100', 'rent*12/price*100', '3.6']]], 'invoice_gst': ['GST Invoice', 'GST Invoice with live calculations in your browser.', [('qty', 'Qty', 12), ('unit_price', 'Unit price', 450), ('discount_pct', 'Discount pct', 5), ('gst_pct', 'Gst pct', 18), ('shipping', 'Shipping', 150), ('paid', 'Paid', 3000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['subtotal', 'qty*unit_price', 'qty*unit_price', '5400'], ['discount', 'qty*unit_price*discount_pct/100', 'qty*unit_price*discount_pct/100', '270'], ['taxable', 'qty*unit_price*(1-discount_pct/100)', 'qty*unit_price*(1-discount_pct/100)', '5130'], ['gst', 'qty*unit_price*(1-discount_pct/100)*gst_pct/100', 'qty*unit_price*(1-discount_pct/100)*gst_pct/100', '923.4'], ['grand_total', 'qty*unit_price*(1-discount_pct/100)*(1+gst_pct/100)+shipping', 'qty*unit_price*(1-discount_pct/100)*(1+gst_pct/100)+shipping', '6203.4'], ['balance_due', 'qty*unit_price*(1-discount_pct/100)*(1+gst_pct/100)+shipping-paid', 'qty*unit_price*(1-discount_pct/100)*(1+gst_pct/100)+shipping-paid', '3203.4']]], 'inventory_eoq': ['Inventory EOQ', 'Inventory EOQ with live calculations in your browser.', [('demand', 'Demand', 12000), ('order_cost', 'Order cost', 500), ('holding_cost', 'Holding cost', 20), ('lead_days', 'Lead days', 7), ('daily_sd', 'Daily sd', 10), ('z', 'Z', 1.65)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['eoq', 'sqrt(2*demand*order_cost/holding_cost)', 'sqrt(2*demand*order_cost/holding_cost)', '774.5967'], ['orders_per_year', 'demand/sqrt(2*demand*order_cost/holding_cost)', 'demand/sqrt(2*demand*order_cost/holding_cost)', '15.4919'], ['cycle_days', '365*sqrt(2*demand*order_cost/holding_cost)/demand', '365*sqrt(2*demand*order_cost/holding_cost)/demand', '23.5606'], ['safety_stock', 'z*daily_sd*sqrt(lead_days)', 'z*daily_sd*sqrt(lead_days)', '43.6549'], ['reorder_point', 'demand/365*lead_days+z*daily_sd*sqrt(lead_days)', 'demand/365*lead_days+z*daily_sd*sqrt(lead_days)', '273.7919'], ['annual_cost', 'sqrt(2*demand*order_cost*holding_cost)', 'sqrt(2*demand*order_cost*holding_cost)', '15491.9334']]], 'queue_mm1': ['Queue Simulator Math', 'Queue Simulator Math with live calculations in your browser.', [('arrivals', 'Arrivals', 8), ('service', 'Service', 10), ('servers_cost', 'Servers cost', 200), ('wait_cost', 'Wait cost', 50), ('n', 'N', 3), ('hours', 'Hours', 8)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['utilisation_pct', 'arrivals/service*100', 'arrivals/service*100', '80'], ['avg_in_system', 'arrivals/(service-arrivals)', 'arrivals/(service-arrivals)', '4'], ['avg_in_queue', 'arrivals**2/(service*(service-arrivals))', 'arrivals**2/(service*(service-arrivals))', '3.2'], ['wait_minutes', 'arrivals/(service*(service-arrivals))*60', 'arrivals/(service*(service-arrivals))*60', '24'], ['prob_n', '(1-arrivals/service)*(arrivals/service)**n', '(1-arrivals/service)*(arrivals/service)**n', '0.1024'], ['total_cost', 'hours*(servers_cost+wait_cost*arrivals/(service-arrivals))', 'hours*(servers_cost+wait_cost*arrivals/(service-arrivals))', '3200']]], 'ab_test': ['A/B Test Analyzer', 'A/B Test Analyzer with live calculations in your browser.', [('visitors_a', 'Visitors a', 5000), ('conv_a', 'Conv a', 200), ('visitors_b', 'Visitors b', 5000), ('conv_b', 'Conv b', 250), ('order_value', 'Order value', 500), ('traffic', 'Traffic', 30000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['rate_a_pct', 'conv_a/visitors_a*100', 'conv_a/visitors_a*100', '4'], ['rate_b_pct', 'conv_b/visitors_b*100', 'conv_b/visitors_b*100', '5'], ['lift_pct', '(conv_b/visitors_b/(conv_a/visitors_a)-1)*100', '(conv_b/visitors_b/(conv_a/visitors_a)-1)*100', '25'], ['std_error', 'sqrt((conv_a+conv_b)/(visitors_a+visitors_b)*(1-(conv_a+conv_b)/(visitors_a+visitors_b))*(1/visitors_a+1/visitors_b))', 'sqrt((conv_a+conv_b)/(visitors_a+visitors_b)*(1-(conv_a+conv_b)/(visitors_a+visitors_b))*(1/visitors_a+1/visitors_b))', '0.0041'], ['z_score', '(conv_b/visitors_b-conv_a/visitors_a)/sqrt((conv_a+conv_b)/(visitors_a+visitors_b)*(1-(conv_a+conv_b)/(visitors_a+visitors_b))*(1/visitors_a+1/visitors_b))', '(conv_b/visitors_b-conv_a/visitors_a)/sqrt((conv_a+conv_b)/(visitors_a+visitors_b)*(1-(conv_a+conv_b)/(visitors_a+visitors_b))*(1/visitors_a+1/visitors_b))', '2.4119'], ['extra_revenue', '(conv_b/visitors_b-conv_a/visitors_a)*traffic*order_value', '(conv_b/visitors_b-conv_a/visitors_a)*traffic*order_value', '150000']]], 'youtube_earnings': ['Creator Earnings', 'Creator Earnings with live calculations in your browser.', [('views', 'Views', 100000), ('rpm', 'Rpm', 1.5), ('sponsor', 'Sponsor', 200), ('videos', 'Videos', 8), ('cost_per_video', 'Cost per video', 30), ('growth_pct', 'Growth pct', 5)], 'from math import atan, ceil, cos, exp, floor, log10, pi, sin, sqrt, tan', 'const {abs,atan,ceil,cos,exp,floor,log10,max,sin,sqrt,tan}=Math,pi=Math.PI;', [['ad_income', 'views/1000*rpm', 'views/1000*rpm', '150'], ['total_income', 'views/1000*rpm+sponsor', 'views/1000*rpm+sponsor', '350'], ['total_cost', 'videos*cost_per_video', 'videos*cost_per_video', '240'], ['monthly_profit', 'views/1000*rpm+sponsor-videos*cost_per_video', 'views/1000*rpm+sponsor-videos*cost_per_video', '110'], ['views_to_break_even', 'max(0,videos*cost_per_video-sponsor)/rpm*1000', 'max(0,videos*cost_per_video-sponsor)/rpm*1000', '26666.6667'], ['views_after_year', 'views*(1+growth_pct/100)**12', 'views*(1+growth_pct/100)**12', '179585.6326']]], 'cloud_cost': ['Cloud Cost Estimator', 'Cloud Cost Estimator with live calculations in your browser.', [('instances', 'Instances', 3), ('hourly', 'Hourly', 0.1), ('storage_gb', 'Storage gb', 500), ('gb_price', 'Gb price', 0.08), ('egress_gb', 'Egress gb', 1000), ('egress_price', 'Egress price', 0.09)], 'from math import atan, ceil, cos, exp, floor, log10, pi, sin, sqrt, tan', 'const {abs,atan,ceil,cos,exp,floor,log10,max,sin,sqrt,tan}=Math,pi=Math.PI;', [['compute_month', 'instances*hourly*730', 'instances*hourly*730', '219'], ['storage_month', 'storage_gb*gb_price', 'storage_gb*gb_price', '40'], ['egress_month', 'egress_gb*egress_price', 'egress_gb*egress_price', '90'], ['total_month', 'instances*hourly*730+storage_gb*gb_price+egress_gb*egress_price', 'instances*hourly*730+storage_gb*gb_price+egress_gb*egress_price', '349'], ['total_year', '12*(instances*hourly*730+storage_gb*gb_price+egress_gb*egress_price)', '12*(instances*hourly*730+storage_gb*gb_price+egress_gb*egress_price)', '4188'], ['saving_with_35pct_commit', 'instances*hourly*730*0.35', 'instances*hourly*730*0.35', '76.65']]], 'rc_filter': ['RC Filter Designer', 'RC Filter Designer with live calculations in your browser.', [('r_ohm', 'R ohm', 1000), ('c_nf', 'C nf', 100), ('freq_hz', 'Freq hz', 5000), ('vin', 'Vin', 5), ('r_top', 'R top', 10000), ('r_bottom', 'R bottom', 4700)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['cutoff_hz', '1/(2*pi*r_ohm*c_nf*1e-9)', '1/(2*pi*r_ohm*c_nf*1e-9)', '1591.5494'], ['time_constant_us', 'r_ohm*c_nf/1000', 'r_ohm*c_nf/1000', '100'], ['lowpass_gain', '1/sqrt(1+(2*pi*freq_hz*r_ohm*c_nf*1e-9)**2)', '1/sqrt(1+(2*pi*freq_hz*r_ohm*c_nf*1e-9)**2)', '0.3033'], ['gain_db', '20*log10(1/sqrt(1+(2*pi*freq_hz*r_ohm*c_nf*1e-9)**2))', '20*log10(1/sqrt(1+(2*pi*freq_hz*r_ohm*c_nf*1e-9)**2))', '-10.3621'], ['output_v', 'vin/sqrt(1+(2*pi*freq_hz*r_ohm*c_nf*1e-9)**2)', 'vin/sqrt(1+(2*pi*freq_hz*r_ohm*c_nf*1e-9)**2)', '1.5166'], ['divider_v', 'vin*r_bottom/(r_top+r_bottom)', 'vin*r_bottom/(r_top+r_bottom)', '1.5986']]], 'projectile': ['Projectile Motion', 'Projectile Motion with live calculations in your browser.', [('speed', 'Speed', 20), ('angle_deg', 'Angle deg', 45), ('gravity', 'Gravity', 9.80665), ('mass', 'Mass', 0.5), ('start_height', 'Start height', 0), ('at_time', 'At time', 1)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['flight_s', '(speed*sin(angle_deg*pi/180)+sqrt((speed*sin(angle_deg*pi/180))**2+2*gravity*start_height))/gravity', '(speed*sin(angle_deg*pi/180)+sqrt((speed*sin(angle_deg*pi/180))**2+2*gravity*start_height))/gravity', '2.8842'], ['range_m', 'speed*cos(angle_deg*pi/180)*(speed*sin(angle_deg*pi/180)+sqrt((speed*sin(angle_deg*pi/180))**2+2*gravity*start_height))/gravity', 'speed*cos(angle_deg*pi/180)*(speed*sin(angle_deg*pi/180)+sqrt((speed*sin(angle_deg*pi/180))**2+2*gravity*start_height))/gravity', '40.7886'], ['peak_m', 'start_height+(speed*sin(angle_deg*pi/180))**2/(2*gravity)', 'start_height+(speed*sin(angle_deg*pi/180))**2/(2*gravity)', '10.1972'], ['x_at_time', 'speed*cos(angle_deg*pi/180)*at_time', 'speed*cos(angle_deg*pi/180)*at_time', '14.1421'], ['y_at_time', 'start_height+speed*sin(angle_deg*pi/180)*at_time-gravity*at_time**2/2', 'start_height+speed*sin(angle_deg*pi/180)*at_time-gravity*at_time**2/2', '9.2388'], ['launch_energy_j', 'mass*speed**2/2', 'mass*speed**2/2', '100']]], 'stair_design': ['Stair Designer', 'Stair Designer with live calculations in your browser.', [('total_rise_mm', 'Total rise mm', 3000), ('riser_mm', 'Riser mm', 170), ('tread_mm', 'Tread mm', 280), ('width_mm', 'Width mm', 1000), ('waist_mm', 'Waist mm', 150), ('landing_mm', 'Landing mm', 1000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['risers', 'ceil(total_rise_mm/riser_mm)', 'ceil(total_rise_mm/riser_mm)', '18'], ['actual_riser_mm', 'total_rise_mm/ceil(total_rise_mm/riser_mm)', 'total_rise_mm/ceil(total_rise_mm/riser_mm)', '166.6667'], ['going_mm', '(ceil(total_rise_mm/riser_mm)-1)*tread_mm', '(ceil(total_rise_mm/riser_mm)-1)*tread_mm', '4760'], ['angle_deg', 'atan(total_rise_mm/ceil(total_rise_mm/riser_mm)/tread_mm)*180/pi', 'atan(total_rise_mm/ceil(total_rise_mm/riser_mm)/tread_mm)*180/pi', '30.7627'], ['comfort_2r_plus_t', '2*total_rise_mm/ceil(total_rise_mm/riser_mm)+tread_mm', '2*total_rise_mm/ceil(total_rise_mm/riser_mm)+tread_mm', '613.3333'], ['total_run_mm', '(ceil(total_rise_mm/riser_mm)-1)*tread_mm+landing_mm', '(ceil(total_rise_mm/riser_mm)-1)*tread_mm+landing_mm', '5760']]], 'fish_pond': ['Fish Pond Planner', 'Fish Pond Planner with live calculations in your browser.', [('area_m2', 'Area m2', 1000), ('depth_m', 'Depth m', 1.5), ('per_m2', 'Per m2', 3), ('survival_pct', 'Survival pct', 85), ('final_g', 'Final g', 800), ('fcr', 'Fcr', 1.6)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['water_m3', 'area_m2*depth_m', 'area_m2*depth_m', '1500'], ['fingerlings', 'area_m2*per_m2', 'area_m2*per_m2', '3000'], ['harvest_fish', 'floor(area_m2*per_m2*survival_pct/100)', 'floor(area_m2*per_m2*survival_pct/100)', '2550'], ['harvest_kg', 'floor(area_m2*per_m2*survival_pct/100)*final_g/1000', 'floor(area_m2*per_m2*survival_pct/100)*final_g/1000', '2040'], ['feed_kg', 'floor(area_m2*per_m2*survival_pct/100)*final_g/1000*fcr', 'floor(area_m2*per_m2*survival_pct/100)*final_g/1000*fcr', '3264'], ['kg_per_m2', 'floor(area_m2*per_m2*survival_pct/100)*final_g/1000/area_m2', 'floor(area_m2*per_m2*survival_pct/100)*final_g/1000/area_m2', '2.04']]], 'event_budget': ['Event Budget', 'Event Budget with live calculations in your browser.', [('guests', 'Guests', 200), ('per_plate', 'Per plate', 350), ('venue', 'Venue', 40000), ('decor', 'Decor', 25000), ('ticket', 'Ticket', 600), ('buffer_pct', 'Buffer pct', 10)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['catering', 'guests*per_plate', 'guests*per_plate', '70000'], ['base_cost', 'guests*per_plate+venue+decor', 'guests*per_plate+venue+decor', '135000'], ['with_buffer', '(guests*per_plate+venue+decor)*(1+buffer_pct/100)', '(guests*per_plate+venue+decor)*(1+buffer_pct/100)', '148500'], ['per_guest', '(guests*per_plate+venue+decor)*(1+buffer_pct/100)/guests', '(guests*per_plate+venue+decor)*(1+buffer_pct/100)/guests', '742.5'], ['ticket_surplus', 'guests*ticket-(guests*per_plate+venue+decor)*(1+buffer_pct/100)', 'guests*ticket-(guests*per_plate+venue+decor)*(1+buffer_pct/100)', '-28500'], ['break_even_guests', 'ceil((venue+decor)*(1+buffer_pct/100)/(ticket-per_plate*(1+buffer_pct/100)))', 'ceil((venue+decor)*(1+buffer_pct/100)/(ticket-per_plate*(1+buffer_pct/100)))', '333']]], 'sleep_study': ['Study Time Planner', 'Study Time Planner with live calculations in your browser.', [('chapters', 'Chapters', 24), ('hours_per_chapter', 'Hours per chapter', 2.5), ('days_left', 'Days left', 30), ('daily_hours', 'Daily hours', 3), ('revision_pct', 'Revision pct', 25), ('done', 'Done', 6)], 'from math import atan, ceil, cos, exp, floor, log10, pi, sin, sqrt, tan', 'const {abs,atan,ceil,cos,exp,floor,log10,max,sin,sqrt,tan}=Math,pi=Math.PI;', [['chapters_left', 'chapters-done', 'chapters-done', '18'], ['study_hours', '(chapters-done)*hours_per_chapter', '(chapters-done)*hours_per_chapter', '45'], ['with_revision', '(chapters-done)*hours_per_chapter*(1+revision_pct/100)', '(chapters-done)*hours_per_chapter*(1+revision_pct/100)', '56.25'], ['available_hours', 'days_left*daily_hours', 'days_left*daily_hours', '90'], ['hours_needed_per_day', '(chapters-done)*hours_per_chapter*(1+revision_pct/100)/days_left', '(chapters-done)*hours_per_chapter*(1+revision_pct/100)/days_left', '1.875'], ['days_to_finish', 'ceil((chapters-done)*hours_per_chapter*(1+revision_pct/100)/daily_hours)', 'ceil((chapters-done)*hours_per_chapter*(1+revision_pct/100)/daily_hours)', '19']]], 'payroll': ['Payroll Breakdown', 'Payroll Breakdown with live calculations in your browser.', [('basic', 'Basic', 30000), ('hra_pct', 'Hra pct', 40), ('allowance', 'Allowance', 5000), ('pf_pct', 'Pf pct', 12), ('tax_pct', 'Tax pct', 5), ('overtime_hours', 'Overtime hours', 10)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['hra', 'basic*hra_pct/100', 'basic*hra_pct/100', '12000'], ['gross', 'basic+basic*hra_pct/100+allowance', 'basic+basic*hra_pct/100+allowance', '47000'], ['pf', 'basic*pf_pct/100', 'basic*pf_pct/100', '3600'], ['tax', '(basic+basic*hra_pct/100+allowance)*tax_pct/100', '(basic+basic*hra_pct/100+allowance)*tax_pct/100', '2350'], ['net', 'basic+basic*hra_pct/100+allowance-basic*pf_pct/100-(basic+basic*hra_pct/100+allowance)*tax_pct/100', 'basic+basic*hra_pct/100+allowance-basic*pf_pct/100-(basic+basic*hra_pct/100+allowance)*tax_pct/100', '41050'], ['overtime_pay', 'basic/208*2*overtime_hours', 'basic/208*2*overtime_hours', '2884.6154']]], 'oee': ['Factory OEE', 'Factory OEE with live calculations in your browser.', [('planned_min', 'Planned min', 480), ('downtime_min', 'Downtime min', 45), ('ideal_cycle_s', 'Ideal cycle s', 30), ('total_count', 'Total count', 750), ('good_count', 'Good count', 720), ('takt_demand', 'Takt demand', 800)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['run_time', 'planned_min-downtime_min', 'planned_min-downtime_min', '435'], ['availability_pct', '(planned_min-downtime_min)/planned_min*100', '(planned_min-downtime_min)/planned_min*100', '90.625'], ['performance_pct', 'ideal_cycle_s*total_count/((planned_min-downtime_min)*60)*100', 'ideal_cycle_s*total_count/((planned_min-downtime_min)*60)*100', '86.2069'], ['quality_pct', 'good_count/total_count*100', 'good_count/total_count*100', '96'], ['oee_pct', 'ideal_cycle_s*good_count/(planned_min*60)*100', 'ideal_cycle_s*good_count/(planned_min*60)*100', '75'], ['takt_s', 'planned_min*60/takt_demand', 'planned_min*60/takt_demand', '36']]], 'solar_home': ['Home Solar Payback', 'Home Solar Payback with live calculations in your browser.', [('monthly_units', 'Monthly units', 300), ('sun_hours', 'Sun hours', 4.5), ('panel_w', 'Panel w', 450), ('tariff', 'Tariff', 8), ('cost_per_kw', 'Cost per kw', 55000), ('performance', 'Performance', 0.78)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['system_kw', 'monthly_units/30/(sun_hours*performance)', 'monthly_units/30/(sun_hours*performance)', '2.849'], ['panels', 'ceil(monthly_units/30/(sun_hours*performance)*1000/panel_w)', 'ceil(monthly_units/30/(sun_hours*performance)*1000/panel_w)', '7'], ['cost', 'monthly_units/30/(sun_hours*performance)*cost_per_kw', 'monthly_units/30/(sun_hours*performance)*cost_per_kw', '156695.1567'], ['yearly_saving', 'monthly_units*12*tariff', 'monthly_units*12*tariff', '28800'], ['payback_years', 'cost_per_kw/(30*sun_hours*performance*12*tariff)', 'cost_per_kw/(30*sun_hours*performance*12*tariff)', '5.4408'], ['roof_m2', 'ceil(monthly_units/30/(sun_hours*performance)*1000/panel_w)*2.2', 'ceil(monthly_units/30/(sun_hours*performance)*1000/panel_w)*2.2', '15.4']]], 'inverter_backup': ['Inverter Backup', 'Inverter Backup with live calculations in your browser.', [('load_w', 'Load w', 300), ('battery_ah', 'Battery ah', 150), ('volts', 'Volts', 12), ('efficiency', 'Efficiency', 0.85), ('dod', 'Dod', 0.8), ('charge_a', 'Charge a', 15)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['usable_wh', 'battery_ah*volts*dod*efficiency', 'battery_ah*volts*dod*efficiency', '1224'], ['backup_hours', 'battery_ah*volts*dod*efficiency/load_w', 'battery_ah*volts*dod*efficiency/load_w', '4.08'], ['dc_current', 'load_w/(volts*efficiency)', 'load_w/(volts*efficiency)', '29.4118'], ['inverter_va', 'load_w*1.25/0.8', 'load_w*1.25/0.8', '468.75'], ['recharge_hours', 'battery_ah*dod*1.2/charge_a', 'battery_ah*dod*1.2/charge_a', '9.6'], ['batteries_for_8h', 'ceil(load_w*8/(battery_ah*volts*dod*efficiency))', 'ceil(load_w*8/(battery_ah*volts*dod*efficiency))', '2']]], 'wire_size': ['Cable Voltage Drop', 'Cable Voltage Drop with live calculations in your browser.', [('amps', 'Amps', 16), ('length_m', 'Length m', 30), ('area_mm2', 'Area mm2', 2.5), ('volts', 'Volts', 230), ('max_drop_pct', 'Max drop pct', 3), ('pf', 'Pf', 0.9)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['resistance_ohm', '2*length_m*0.0175/area_mm2', '2*length_m*0.0175/area_mm2', '0.42'], ['drop_v', 'amps*2*length_m*0.0175/area_mm2', 'amps*2*length_m*0.0175/area_mm2', '6.72'], ['drop_pct', 'amps*2*length_m*0.0175/area_mm2/volts*100', 'amps*2*length_m*0.0175/area_mm2/volts*100', '2.9217'], ['loss_w', 'amps**2*2*length_m*0.0175/area_mm2', 'amps**2*2*length_m*0.0175/area_mm2', '107.52'], ['load_w', 'volts*amps*pf', 'volts*amps*pf', '3312'], ['min_area_mm2', '2*length_m*0.0175*amps/(volts*max_drop_pct/100)', '2*length_m*0.0175*amps/(volts*max_drop_pct/100)', '2.4348']]], 'fuel_trip': ['Road Trip Cost', 'Road Trip Cost with live calculations in your browser.', [('distance_km', 'Distance km', 450), ('kmpl', 'Kmpl', 15), ('fuel_price', 'Fuel price', 105), ('toll', 'Toll', 400), ('people', 'People', 4), ('speed_kmh', 'Speed kmh', 60)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['litres', 'distance_km/kmpl', 'distance_km/kmpl', '30'], ['fuel_cost', 'distance_km/kmpl*fuel_price', 'distance_km/kmpl*fuel_price', '3150'], ['total', 'distance_km/kmpl*fuel_price+toll', 'distance_km/kmpl*fuel_price+toll', '3550'], ['per_person', '(distance_km/kmpl*fuel_price+toll)/people', '(distance_km/kmpl*fuel_price+toll)/people', '887.5'], ['drive_hours', 'distance_km/speed_kmh', 'distance_km/speed_kmh', '7.5'], ['co2_kg', 'distance_km/kmpl*2.31', 'distance_km/kmpl*2.31', '69.3']]], 'brick_wall': ['Brick Wall Estimator', 'Brick Wall Estimator with live calculations in your browser.', [('length_m', 'Length m', 10), ('height_m', 'Height m', 3), ('thickness_m', 'Thickness m', 0.23), ('brick_price', 'Brick price', 9), ('cement_price', 'Cement price', 400), ('openings_m2', 'Openings m2', 4)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['net_area_m2', 'length_m*height_m-openings_m2', 'length_m*height_m-openings_m2', '26'], ['volume_m3', '(length_m*height_m-openings_m2)*thickness_m', '(length_m*height_m-openings_m2)*thickness_m', '5.98'], ['bricks', 'ceil((length_m*height_m-openings_m2)*thickness_m*500)', 'ceil((length_m*height_m-openings_m2)*thickness_m*500)', '2990'], ['mortar_m3', '(length_m*height_m-openings_m2)*thickness_m*0.3', '(length_m*height_m-openings_m2)*thickness_m*0.3', '1.794'], ['cement_bags', 'ceil((length_m*height_m-openings_m2)*thickness_m*0.3*1.33/7/0.035)', 'ceil((length_m*height_m-openings_m2)*thickness_m*0.3*1.33/7/0.035)', '10'], ['material_cost', 'ceil((length_m*height_m-openings_m2)*thickness_m*500)*brick_price+ceil((length_m*height_m-openings_m2)*thickness_m*0.3*1.33/7/0.035)*cement_price', 'ceil((length_m*height_m-openings_m2)*thickness_m*500)*brick_price+ceil((length_m*height_m-openings_m2)*thickness_m*0.3*1.33/7/0.035)*cement_price', '30910']]], 'concrete_mix': ['Concrete Mix M20', 'Concrete Mix M20 with live calculations in your browser.', [('length_m', 'Length m', 5), ('width_m', 'Width m', 4), ('depth_m', 'Depth m', 0.15), ('waste_pct', 'Waste pct', 5), ('wc_ratio', 'Wc ratio', 0.5), ('bag_price', 'Bag price', 400)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['wet_volume', 'length_m*width_m*depth_m*(1+waste_pct/100)', 'length_m*width_m*depth_m*(1+waste_pct/100)', '3.15'], ['dry_volume', 'length_m*width_m*depth_m*(1+waste_pct/100)*1.54', 'length_m*width_m*depth_m*(1+waste_pct/100)*1.54', '4.851'], ['cement_bags', 'ceil(length_m*width_m*depth_m*(1+waste_pct/100)*1.54/5.5/0.0347)', 'ceil(length_m*width_m*depth_m*(1+waste_pct/100)*1.54/5.5/0.0347)', '26'], ['sand_m3', 'length_m*width_m*depth_m*(1+waste_pct/100)*1.54*1.5/5.5', 'length_m*width_m*depth_m*(1+waste_pct/100)*1.54*1.5/5.5', '1.323'], ['aggregate_m3', 'length_m*width_m*depth_m*(1+waste_pct/100)*1.54*3/5.5', 'length_m*width_m*depth_m*(1+waste_pct/100)*1.54*3/5.5', '2.646'], ['water_l', 'ceil(length_m*width_m*depth_m*(1+waste_pct/100)*1.54/5.5/0.0347)*50*wc_ratio', 'ceil(length_m*width_m*depth_m*(1+waste_pct/100)*1.54/5.5/0.0347)*50*wc_ratio', '650']]], 'crop_profit': ['Crop Profit Planner', 'Crop Profit Planner with live calculations in your browser.', [('acres', 'Acres', 3), ('yield_q', 'Yield q', 18), ('price_q', 'Price q', 2200), ('seed_cost', 'Seed cost', 2500), ('fertilizer', 'Fertilizer', 6000), ('labour', 'Labour', 9000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['production_q', 'acres*yield_q', 'acres*yield_q', '54'], ['revenue', 'acres*yield_q*price_q', 'acres*yield_q*price_q', '118800'], ['cost', 'acres*(seed_cost+fertilizer+labour)', 'acres*(seed_cost+fertilizer+labour)', '52500'], ['profit', 'acres*(yield_q*price_q-seed_cost-fertilizer-labour)', 'acres*(yield_q*price_q-seed_cost-fertilizer-labour)', '66300'], ['break_even_price', '(seed_cost+fertilizer+labour)/yield_q', '(seed_cost+fertilizer+labour)/yield_q', '972.2222'], ['return_pct', '(yield_q*price_q-seed_cost-fertilizer-labour)/(seed_cost+fertilizer+labour)*100', '(yield_q*price_q-seed_cost-fertilizer-labour)/(seed_cost+fertilizer+labour)*100', '126.2857']]], 'ohm_led': ['LED Resistor Designer', 'LED Resistor Designer with live calculations in your browser.', [('supply_v', 'Supply v', 12), ('led_v', 'Led v', 3.2), ('led_ma', 'Led ma', 20), ('leds', 'Leds', 3), ('battery_mah', 'Battery mah', 2000), ('strings', 'Strings', 2)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['headroom_v', 'supply_v-led_v*leds', 'supply_v-led_v*leds', '2.4'], ['resistor_ohm', '(supply_v-led_v*leds)/(led_ma/1000)', '(supply_v-led_v*leds)/(led_ma/1000)', '120'], ['resistor_mw', '(supply_v-led_v*leds)*led_ma', '(supply_v-led_v*leds)*led_ma', '48'], ['total_ma', 'led_ma*strings', 'led_ma*strings', '40'], ['efficiency_pct', 'led_v*leds/supply_v*100', 'led_v*leds/supply_v*100', '80'], ['battery_hours', 'battery_mah/(led_ma*strings)', 'battery_mah/(led_ma*strings)', '50']]], 'timer555': ['555 Timer Designer', '555 Timer Designer with live calculations in your browser.', [('r1_kohm', 'R1 kohm', 10), ('r2_kohm', 'R2 kohm', 47), ('c_uf', 'C uf', 10), ('vcc', 'Vcc', 9), ('mono_r_kohm', 'Mono r kohm', 100), ('mono_c_uf', 'Mono c uf', 47)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['high_s', '0.693*(r1_kohm+r2_kohm)*c_uf/1000', '0.693*(r1_kohm+r2_kohm)*c_uf/1000', '0.395'], ['low_s', '0.693*r2_kohm*c_uf/1000', '0.693*r2_kohm*c_uf/1000', '0.3257'], ['frequency_hz', '1000/(0.693*(r1_kohm+2*r2_kohm)*c_uf)', '1000/(0.693*(r1_kohm+2*r2_kohm)*c_uf)', '1.3875'], ['duty_pct', '(r1_kohm+r2_kohm)/(r1_kohm+2*r2_kohm)*100', '(r1_kohm+r2_kohm)/(r1_kohm+2*r2_kohm)*100', '54.8077'], ['mono_pulse_s', '1.1*mono_r_kohm*mono_c_uf/1000', '1.1*mono_r_kohm*mono_c_uf/1000', '5.17'], ['threshold_v', 'vcc*2/3', 'vcc*2/3', '6']]], 'wifi_link': ['Radio Link Budget', 'Radio Link Budget with live calculations in your browser.', [('distance_km', 'Distance km', 1), ('freq_mhz', 'Freq mhz', 2400), ('tx_dbm', 'Tx dbm', 20), ('tx_gain', 'Tx gain', 5), ('rx_gain', 'Rx gain', 5), ('sensitivity', 'Sensitivity', -80)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['path_loss_db', '20*log10(distance_km)+20*log10(freq_mhz)+32.44', '20*log10(distance_km)+20*log10(freq_mhz)+32.44', '100.0442'], ['eirp_dbm', 'tx_dbm+tx_gain', 'tx_dbm+tx_gain', '25'], ['received_dbm', 'tx_dbm+tx_gain+rx_gain-20*log10(distance_km)-20*log10(freq_mhz)-32.44', 'tx_dbm+tx_gain+rx_gain-20*log10(distance_km)-20*log10(freq_mhz)-32.44', '-70.0442'], ['margin_db', 'tx_dbm+tx_gain+rx_gain-20*log10(distance_km)-20*log10(freq_mhz)-32.44-sensitivity', 'tx_dbm+tx_gain+rx_gain-20*log10(distance_km)-20*log10(freq_mhz)-32.44-sensitivity', '9.9558'], ['fresnel_m', '8.657*sqrt(distance_km/(freq_mhz/1000))', '8.657*sqrt(distance_km/(freq_mhz/1000))', '5.5881'], ['wavelength_cm', '29979.2458/freq_mhz', '29979.2458/freq_mhz', '12.4914']]], 'ad_campaign': ['Ad Campaign ROI', 'Ad Campaign ROI with live calculations in your browser.', [('budget', 'Budget', 50000), ('cpc', 'Cpc', 8), ('conversion_pct', 'Conversion pct', 2.5), ('order_value', 'Order value', 1200), ('margin_pct', 'Margin pct', 35), ('repeat_orders', 'Repeat orders', 1.5)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['clicks', 'floor(budget/cpc)', 'floor(budget/cpc)', '6250'], ['orders', 'floor(budget/cpc)*conversion_pct/100', 'floor(budget/cpc)*conversion_pct/100', '156.25'], ['revenue', 'floor(budget/cpc)*conversion_pct/100*order_value', 'floor(budget/cpc)*conversion_pct/100*order_value', '187500'], ['cost_per_order', 'budget/(floor(budget/cpc)*conversion_pct/100)', 'budget/(floor(budget/cpc)*conversion_pct/100)', '320'], ['roas', 'floor(budget/cpc)*conversion_pct/100*order_value/budget', 'floor(budget/cpc)*conversion_pct/100*order_value/budget', '3.75'], ['lifetime_profit', 'floor(budget/cpc)*conversion_pct/100*order_value*repeat_orders*margin_pct/100-budget', 'floor(budget/cpc)*conversion_pct/100*order_value*repeat_orders*margin_pct/100-budget', '48437.5']]], 'retirement': ['Retirement Corpus', 'Retirement Corpus with live calculations in your browser.', [('age', 'Age', 30), ('retire_age', 'Retire age', 60), ('monthly_expense', 'Monthly expense', 30000), ('inflation_pct', 'Inflation pct', 6), ('return_pct', 'Return pct', 11), ('withdraw_pct', 'Withdraw pct', 4)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['years_left', 'retire_age-age', 'retire_age-age', '30'], ['future_expense', 'monthly_expense*(1+inflation_pct/100)**(retire_age-age)', 'monthly_expense*(1+inflation_pct/100)**(retire_age-age)', '172304.7352'], ['corpus', 'monthly_expense*(1+inflation_pct/100)**(retire_age-age)*12/(withdraw_pct/100)', 'monthly_expense*(1+inflation_pct/100)**(retire_age-age)*12/(withdraw_pct/100)', '51691420.5562'], ['monthly_saving', 'monthly_expense*(1+inflation_pct/100)**(retire_age-age)*12/(withdraw_pct/100)*(return_pct/1200)/((1+return_pct/1200)**((retire_age-age)*12)-1)', 'monthly_expense*(1+inflation_pct/100)**(retire_age-age)*12/(withdraw_pct/100)*(return_pct/1200)/((1+return_pct/1200)**((retire_age-age)*12)-1)', '18431.4697'], ['real_return_pct', '((1+return_pct/100)/(1+inflation_pct/100)-1)*100', '((1+return_pct/100)/(1+inflation_pct/100)-1)*100', '4.717'], ['doubling_years', 'log(2)/log(1+return_pct/100)', 'log(2)/log(1+return_pct/100)', '6.6419']]], 'cooling_tower': ['Cooling Tower Check', 'Cooling Tower Check with live calculations in your browser.', [('hot_c', 'Hot c', 40), ('cold_c', 'Cold c', 32), ('wet_bulb_c', 'Wet bulb c', 28), ('flow_m3h', 'Flow m3h', 100), ('cycles', 'Cycles', 4), ('drift_pct', 'Drift pct', 0.02)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['range_c', 'hot_c-cold_c', 'hot_c-cold_c', '8'], ['approach_c', 'cold_c-wet_bulb_c', 'cold_c-wet_bulb_c', '4'], ['effectiveness_pct', '(hot_c-cold_c)/(hot_c-wet_bulb_c)*100', '(hot_c-cold_c)/(hot_c-wet_bulb_c)*100', '66.6667'], ['heat_kw', 'flow_m3h*1000/3600*4.186*(hot_c-cold_c)', 'flow_m3h*1000/3600*4.186*(hot_c-cold_c)', '930.2222'], ['evaporation_m3h', '0.00153*flow_m3h*(hot_c-cold_c)', '0.00153*flow_m3h*(hot_c-cold_c)', '1.224'], ['makeup_m3h', '0.00153*flow_m3h*(hot_c-cold_c)*cycles/(cycles-1)+flow_m3h*drift_pct/100', '0.00153*flow_m3h*(hot_c-cold_c)*cycles/(cycles-1)+flow_m3h*drift_pct/100', '1.652']]], 'tank_drain': ['Pipe Flow Check', 'Pipe Flow Check with live calculations in your browser.', [('diameter_mm', 'Diameter mm', 50), ('velocity', 'Velocity', 1.5), ('length_m', 'Length m', 100), ('friction', 'Friction', 0.02), ('density', 'Density', 1000), ('viscosity', 'Viscosity', 0.001)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos', 'const {ceil,floor,log,log10,max,sqrt,sin,cos}=Math,pi=Math.PI;', [['area_m2', 'pi*(diameter_mm/2000)**2', 'pi*(diameter_mm/2000)**2', '0.002'], ['flow_lps', 'pi*(diameter_mm/2000)**2*velocity*1000', 'pi*(diameter_mm/2000)**2*velocity*1000', '2.9452'], ['reynolds', 'density*velocity*diameter_mm/1000/viscosity', 'density*velocity*diameter_mm/1000/viscosity', '75000'], ['head_loss_m', 'friction*length_m/(diameter_mm/1000)*velocity**2/(2*9.80665)', 'friction*length_m/(diameter_mm/1000)*velocity**2/(2*9.80665)', '4.5887'], ['pressure_drop_kpa', 'friction*length_m/(diameter_mm/1000)*density*velocity**2/2000', 'friction*length_m/(diameter_mm/1000)*density*velocity**2/2000', '45'], ['fill_1000l_min', '1/(pi*(diameter_mm/2000)**2*velocity*60)', '1/(pi*(diameter_mm/2000)**2*velocity*60)', '5.6588']]], 'restaurant': ['Restaurant Dish Costing', 'Restaurant Dish Costing with live calculations in your browser.', [('ingredient_cost', 'Ingredient cost', 80), ('labour_cost', 'Labour cost', 25), ('overhead', 'Overhead', 20), ('food_cost_pct', 'Food cost pct', 32), ('plates_per_day', 'Plates per day', 60), ('fixed_daily', 'Fixed daily', 2000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['plate_cost', 'ingredient_cost+labour_cost+overhead', 'ingredient_cost+labour_cost+overhead', '125'], ['menu_price', 'ingredient_cost/(food_cost_pct/100)', 'ingredient_cost/(food_cost_pct/100)', '250'], ['margin_per_plate', 'ingredient_cost/(food_cost_pct/100)-ingredient_cost-labour_cost-overhead', 'ingredient_cost/(food_cost_pct/100)-ingredient_cost-labour_cost-overhead', '125'], ['daily_revenue', 'ingredient_cost/(food_cost_pct/100)*plates_per_day', 'ingredient_cost/(food_cost_pct/100)*plates_per_day', '15000'], ['daily_profit', '(ingredient_cost/(food_cost_pct/100)-ingredient_cost-labour_cost-overhead)*plates_per_day-fixed_daily', '(ingredient_cost/(food_cost_pct/100)-ingredient_cost-labour_cost-overhead)*plates_per_day-fixed_daily', '5500'], ['break_even_plates', 'ceil(fixed_daily/(ingredient_cost/(food_cost_pct/100)-ingredient_cost-labour_cost-overhead))', 'ceil(fixed_daily/(ingredient_cost/(food_cost_pct/100)-ingredient_cost-labour_cost-overhead))', '16']]], 'freelancer': ['Freelance Rate', 'Freelance Rate with live calculations in your browser.', [('target_income', 'Target income', 900000), ('expenses', 'Expenses', 150000), ('tax_pct', 'Tax pct', 15), ('weeks', 'Weeks', 46), ('billable_hours', 'Billable hours', 25), ('project_hours', 'Project hours', 40)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['revenue_needed', '(target_income+expenses)/(1-tax_pct/100)', '(target_income+expenses)/(1-tax_pct/100)', '1235294.1176'], ['yearly_hours', 'weeks*billable_hours', 'weeks*billable_hours', '1150'], ['hourly_rate', '(target_income+expenses)/(1-tax_pct/100)/(weeks*billable_hours)', '(target_income+expenses)/(1-tax_pct/100)/(weeks*billable_hours)', '1074.1688'], ['day_rate', '(target_income+expenses)/(1-tax_pct/100)/(weeks*billable_hours)*8', '(target_income+expenses)/(1-tax_pct/100)/(weeks*billable_hours)*8', '8593.3504'], ['project_quote', '(target_income+expenses)/(1-tax_pct/100)/(weeks*billable_hours)*project_hours', '(target_income+expenses)/(1-tax_pct/100)/(weeks*billable_hours)*project_hours', '42966.7519'], ['monthly_billing', '(target_income+expenses)/(1-tax_pct/100)/12', '(target_income+expenses)/(1-tax_pct/100)/12', '102941.1765']]], 'subscription': ['Subscription Metrics', 'Subscription Metrics with live calculations in your browser.', [('start_users', 'Start users', 1000), ('new_users', 'New users', 150), ('churned', 'Churned', 60), ('arpu', 'Arpu', 299), ('margin_pct', 'Margin pct', 75), ('cac', 'Cac', 900)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['end_users', 'start_users+new_users-churned', 'start_users+new_users-churned', '1090'], ['churn_pct', 'churned/start_users*100', 'churned/start_users*100', '6'], ['mrr', '(start_users+new_users-churned)*arpu', '(start_users+new_users-churned)*arpu', '325910'], ['lifetime_months', 'start_users/churned', 'start_users/churned', '16.6667'], ['ltv', 'arpu*margin_pct/100*start_users/churned', 'arpu*margin_pct/100*start_users/churned', '3737.5'], ['ltv_to_cac', 'arpu*margin_pct/100*start_users/churned/cac', 'arpu*margin_pct/100*start_users/churned/cac', '4.1528']]], 'import_cost': ['Import Landed Cost', 'Import Landed Cost with live calculations in your browser.', [('goods_value', 'Goods value', 100000), ('freight', 'Freight', 12000), ('insurance', 'Insurance', 1500), ('duty_pct', 'Duty pct', 10), ('vat_pct', 'Vat pct', 18), ('units', 'Units', 500)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['cif', 'goods_value+freight+insurance', 'goods_value+freight+insurance', '113500'], ['duty', '(goods_value+freight+insurance)*duty_pct/100', '(goods_value+freight+insurance)*duty_pct/100', '11350'], ['vat', '(goods_value+freight+insurance)*(1+duty_pct/100)*vat_pct/100', '(goods_value+freight+insurance)*(1+duty_pct/100)*vat_pct/100', '22473'], ['landed', '(goods_value+freight+insurance)*(1+duty_pct/100)*(1+vat_pct/100)', '(goods_value+freight+insurance)*(1+duty_pct/100)*(1+vat_pct/100)', '147323'], ['per_unit', '(goods_value+freight+insurance)*(1+duty_pct/100)*(1+vat_pct/100)/units', '(goods_value+freight+insurance)*(1+duty_pct/100)*(1+vat_pct/100)/units', '294.646'], ['tax_share_pct', '(1-1/((1+duty_pct/100)*(1+vat_pct/100)))*100', '(1-1/((1+duty_pct/100)*(1+vat_pct/100)))*100', '22.9584']]], 'ev_charging': ['EV Charging Planner', 'EV Charging Planner with live calculations in your browser.', [('battery_kwh', 'Battery kwh', 40), ('from_pct', 'From pct', 20), ('to_pct', 'To pct', 80), ('charger_kw', 'Charger kw', 7.2), ('efficiency', 'Efficiency', 0.9), ('tariff', 'Tariff', 9)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['energy_needed_kwh', 'battery_kwh*(to_pct-from_pct)/100', 'battery_kwh*(to_pct-from_pct)/100', '24'], ['grid_kwh', 'battery_kwh*(to_pct-from_pct)/100/efficiency', 'battery_kwh*(to_pct-from_pct)/100/efficiency', '26.6667'], ['hours', 'battery_kwh*(to_pct-from_pct)/100/(charger_kw*efficiency)', 'battery_kwh*(to_pct-from_pct)/100/(charger_kw*efficiency)', '3.7037'], ['cost', 'battery_kwh*(to_pct-from_pct)/100/efficiency*tariff', 'battery_kwh*(to_pct-from_pct)/100/efficiency*tariff', '240'], ['range_km', 'battery_kwh*(to_pct-from_pct)/100*7', 'battery_kwh*(to_pct-from_pct)/100*7', '168'], ['cost_per_km', 'tariff/(7*efficiency)', 'tariff/(7*efficiency)', '1.4286']]], 'drone': ['Drone Flight Time', 'Drone Flight Time with live calculations in your browser.', [('battery_mah', 'Battery mah', 5000), ('volts', 'Volts', 14.8), ('weight_g', 'Weight g', 1500), ('thrust_per_motor_g', 'Thrust per motor g', 900), ('motors', 'Motors', 4), ('watts_per_kg', 'Watts per kg', 170)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['energy_wh', 'battery_mah*volts/1000', 'battery_mah*volts/1000', '74'], ['hover_w', 'weight_g/1000*watts_per_kg', 'weight_g/1000*watts_per_kg', '255'], ['flight_min', 'battery_mah*volts/1000*0.8/(weight_g/1000*watts_per_kg)*60', 'battery_mah*volts/1000*0.8/(weight_g/1000*watts_per_kg)*60', '13.9294'], ['thrust_to_weight', 'thrust_per_motor_g*motors/weight_g', 'thrust_per_motor_g*motors/weight_g', '2.4'], ['payload_limit_g', 'thrust_per_motor_g*motors/2-weight_g', 'thrust_per_motor_g*motors/2-weight_g', '300'], ['average_amps', 'weight_g/1000*watts_per_kg/volts', 'weight_g/1000*watts_per_kg/volts', '17.2297']]], 'cycling': ['Cycling Power', 'Cycling Power with live calculations in your browser.', [('speed_kmh', 'Speed kmh', 25), ('mass_kg', 'Mass kg', 80), ('grade_pct', 'Grade pct', 2), ('cda', 'Cda', 0.32), ('crr', 'Crr', 0.005), ('hours', 'Hours', 2)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['rolling_w', 'crr*mass_kg*9.80665*speed_kmh/3.6', 'crr*mass_kg*9.80665*speed_kmh/3.6', '27.2407'], ['climbing_w', 'grade_pct/100*mass_kg*9.80665*speed_kmh/3.6', 'grade_pct/100*mass_kg*9.80665*speed_kmh/3.6', '108.9628'], ['aero_w', '0.5*1.225*cda*(speed_kmh/3.6)**3', '0.5*1.225*cda*(speed_kmh/3.6)**3', '65.64'], ['total_w', '(crr+grade_pct/100)*mass_kg*9.80665*speed_kmh/3.6+0.5*1.225*cda*(speed_kmh/3.6)**3', '(crr+grade_pct/100)*mass_kg*9.80665*speed_kmh/3.6+0.5*1.225*cda*(speed_kmh/3.6)**3', '201.8435'], ['distance_km', 'speed_kmh*hours', 'speed_kmh*hours', '50'], ['work_kj', '((crr+grade_pct/100)*mass_kg*9.80665*speed_kmh/3.6+0.5*1.225*cda*(speed_kmh/3.6)**3)*hours*3.6', '((crr+grade_pct/100)*mass_kg*9.80665*speed_kmh/3.6+0.5*1.225*cda*(speed_kmh/3.6)**3)*hours*3.6', '1453.273']]], 'aquarium': ['Aquarium Setup', 'Aquarium Setup with live calculations in your browser.', [('length_cm', 'Length cm', 90), ('width_cm', 'Width cm', 45), ('height_cm', 'Height cm', 45), ('change_pct', 'Change pct', 30), ('turnover', 'Turnover', 6), ('watts_per_litre', 'Watts per litre', 1)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['volume_l', 'length_cm*width_cm*height_cm/1000', 'length_cm*width_cm*height_cm/1000', '182.25'], ['water_change_l', 'length_cm*width_cm*height_cm/1000*change_pct/100', 'length_cm*width_cm*height_cm/1000*change_pct/100', '54.675'], ['filter_lph', 'length_cm*width_cm*height_cm/1000*turnover', 'length_cm*width_cm*height_cm/1000*turnover', '1093.5'], ['heater_w', 'length_cm*width_cm*height_cm/1000*watts_per_litre', 'length_cm*width_cm*height_cm/1000*watts_per_litre', '182.25'], ['filled_weight_kg', 'length_cm*width_cm*height_cm/1000*1.3', 'length_cm*width_cm*height_cm/1000*1.3', '236.925'], ['floor_load_kg_m2', 'length_cm*width_cm*height_cm/1000/(length_cm*width_cm/10000)', 'length_cm*width_cm*height_cm/1000/(length_cm*width_cm/10000)', '450']]], 'paint_job': ['Painting Estimator', 'Painting Estimator with live calculations in your browser.', [('length_m', 'Length m', 5), ('width_m', 'Width m', 4), ('height_m', 'Height m', 3), ('openings_m2', 'Openings m2', 5), ('coats', 'Coats', 2), ('coverage_m2', 'Coverage m2', 12)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['wall_area', '2*(length_m+width_m)*height_m-openings_m2', '2*(length_m+width_m)*height_m-openings_m2', '49'], ['ceiling_area', 'length_m*width_m', 'length_m*width_m', '20'], ['paint_l', '(2*(length_m+width_m)*height_m-openings_m2+length_m*width_m)*coats/coverage_m2', '(2*(length_m+width_m)*height_m-openings_m2+length_m*width_m)*coats/coverage_m2', '11.5'], ['primer_l', '(2*(length_m+width_m)*height_m-openings_m2+length_m*width_m)/10', '(2*(length_m+width_m)*height_m-openings_m2+length_m*width_m)/10', '6.9'], ['putty_kg', '(2*(length_m+width_m)*height_m-openings_m2+length_m*width_m)*1.2', '(2*(length_m+width_m)*height_m-openings_m2+length_m*width_m)*1.2', '82.8'], ['labour_days', 'ceil((2*(length_m+width_m)*height_m-openings_m2+length_m*width_m)*coats/100)', 'ceil((2*(length_m+width_m)*height_m-openings_m2+length_m*width_m)*coats/100)', '2']]], 'dairy': ['Dairy Farm Planner', 'Dairy Farm Planner with live calculations in your browser.', [('cows', 'Cows', 10), ('litres_per_cow', 'Litres per cow', 12), ('milk_price', 'Milk price', 45), ('feed_per_cow', 'Feed per cow', 220), ('labour_daily', 'Labour daily', 800), ('days', 'Days', 30)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['daily_litres', 'cows*litres_per_cow', 'cows*litres_per_cow', '120'], ['revenue', 'cows*litres_per_cow*milk_price*days', 'cows*litres_per_cow*milk_price*days', '162000'], ['feed_cost', 'cows*feed_per_cow*days', 'cows*feed_per_cow*days', '66000'], ['labour_cost', 'labour_daily*days', 'labour_daily*days', '24000'], ['profit', '(cows*litres_per_cow*milk_price-cows*feed_per_cow-labour_daily)*days', '(cows*litres_per_cow*milk_price-cows*feed_per_cow-labour_daily)*days', '72000'], ['cost_per_litre', '(cows*feed_per_cow+labour_daily)/(cows*litres_per_cow)', '(cows*feed_per_cow+labour_daily)/(cows*litres_per_cow)', '25']]], 'orbit': ['Satellite Orbit', 'Satellite Orbit with live calculations in your browser.', [('altitude_km', 'Altitude km', 500), ('mass_kg', 'Mass kg', 100), ('earth_radius_km', 'Earth radius km', 6371), ('mu', 'Mu', 398600.4418), ('min_elevation', 'Min elevation', 0), ('days', 'Days', 1)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['radius_km', 'earth_radius_km+altitude_km', 'earth_radius_km+altitude_km', '6871'], ['velocity_kms', 'sqrt(mu/(earth_radius_km+altitude_km))', 'sqrt(mu/(earth_radius_km+altitude_km))', '7.6166'], ['period_min', '2*pi*sqrt((earth_radius_km+altitude_km)**3/mu)/60', '2*pi*sqrt((earth_radius_km+altitude_km)**3/mu)/60', '94.4691'], ['orbits_per_day', '86400*days/(2*pi*sqrt((earth_radius_km+altitude_km)**3/mu))', '86400*days/(2*pi*sqrt((earth_radius_km+altitude_km)**3/mu))', '15.2431'], ['horizon_km', 'sqrt((earth_radius_km+altitude_km)**2-earth_radius_km**2)', 'sqrt((earth_radius_km+altitude_km)**2-earth_radius_km**2)', '2573.1304'], ['kinetic_gj', '0.5*mass_kg*mu/(earth_radius_km+altitude_km)/1000', '0.5*mass_kg*mu/(earth_radius_km+altitude_km)/1000', '2.9006']]], 'sound': ['Sound Level Lab', 'Sound Level Lab with live calculations in your browser.', [('level_db', 'Level db', 90), ('distance1', 'Distance1', 1), ('distance2', 'Distance2', 8), ('sources', 'Sources', 4), ('freq_hz', 'Freq hz', 440), ('temp_c', 'Temp c', 20)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['level_at_distance', 'level_db-20*log10(distance2/distance1)', 'level_db-20*log10(distance2/distance1)', '71.9382'], ['combined_db', 'level_db+10*log10(sources)', 'level_db+10*log10(sources)', '96.0206'], ['intensity_wm2', '10**(level_db/10-12)', '10**(level_db/10-12)', '0.001'], ['sound_speed', '331.3*sqrt(1+temp_c/273.15)', '331.3*sqrt(1+temp_c/273.15)', '343.2146'], ['wavelength_m', '331.3*sqrt(1+temp_c/273.15)/freq_hz', '331.3*sqrt(1+temp_c/273.15)/freq_hz', '0.78'], ['safe_hours', '8/2**((level_db-85)/3)', '8/2**((level_db-85)/3)', '2.5198']]], 'telescope': ['Telescope Calculator', 'Telescope Calculator with live calculations in your browser.', [('aperture_mm', 'Aperture mm', 130), ('focal_mm', 'Focal mm', 900), ('eyepiece_mm', 'Eyepiece mm', 10), ('apparent_fov', 'Apparent fov', 52), ('barlow', 'Barlow', 2), ('pupil_mm', 'Pupil mm', 7)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['f_ratio', 'focal_mm/aperture_mm', 'focal_mm/aperture_mm', '6.9231'], ['magnification', 'focal_mm/eyepiece_mm', 'focal_mm/eyepiece_mm', '90'], ['true_fov_deg', 'apparent_fov*eyepiece_mm/focal_mm', 'apparent_fov*eyepiece_mm/focal_mm', '0.5778'], ['exit_pupil_mm', 'aperture_mm*eyepiece_mm/focal_mm', 'aperture_mm*eyepiece_mm/focal_mm', '1.4444'], ['resolution_arcsec', '116/aperture_mm', '116/aperture_mm', '0.8923'], ['light_gain', '(aperture_mm/pupil_mm)**2', '(aperture_mm/pupil_mm)**2', '344.898']]], 'brewing': ['Fermentation Lab', 'Fermentation Lab with live calculations in your browser.', [('original_gravity', 'Original gravity', 1.05), ('final_gravity', 'Final gravity', 1.01), ('volume_l', 'Volume l', 20), ('serving_ml', 'Serving ml', 330), ('sugar_g_per_l', 'Sugar g per l', 6), ('loss_pct', 'Loss pct', 8)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['abv_pct', '(original_gravity-final_gravity)*131.25', '(original_gravity-final_gravity)*131.25', '5.25'], ['attenuation_pct', '(original_gravity-final_gravity)/(original_gravity-1)*100', '(original_gravity-final_gravity)/(original_gravity-1)*100', '80'], ['usable_l', 'volume_l*(1-loss_pct/100)', 'volume_l*(1-loss_pct/100)', '18.4'], ['bottles', 'floor(volume_l*(1-loss_pct/100)*1000/serving_ml)', 'floor(volume_l*(1-loss_pct/100)*1000/serving_ml)', '55'], ['priming_sugar_g', 'volume_l*(1-loss_pct/100)*sugar_g_per_l', 'volume_l*(1-loss_pct/100)*sugar_g_per_l', '110.4'], ['gravity_points', '(original_gravity-1)*1000', '(original_gravity-1)*1000', '50']]], 'knitting': ['Knitting Gauge', 'Knitting Gauge with live calculations in your browser.', [('stitches_10cm', 'Stitches 10cm', 22), ('rows_10cm', 'Rows 10cm', 30), ('width_cm', 'Width cm', 50), ('length_cm', 'Length cm', 60), ('metres_per_ball', 'Metres per ball', 200), ('metres_per_stitch', 'Metres per stitch', 0.015)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['cast_on', 'ceil(stitches_10cm*width_cm/10)', 'ceil(stitches_10cm*width_cm/10)', '110'], ['total_rows', 'ceil(rows_10cm*length_cm/10)', 'ceil(rows_10cm*length_cm/10)', '180'], ['total_stitches', 'ceil(stitches_10cm*width_cm/10)*ceil(rows_10cm*length_cm/10)', 'ceil(stitches_10cm*width_cm/10)*ceil(rows_10cm*length_cm/10)', '19800'], ['yarn_m', 'ceil(stitches_10cm*width_cm/10)*ceil(rows_10cm*length_cm/10)*metres_per_stitch', 'ceil(stitches_10cm*width_cm/10)*ceil(rows_10cm*length_cm/10)*metres_per_stitch', '297'], ['balls', 'ceil(ceil(stitches_10cm*width_cm/10)*ceil(rows_10cm*length_cm/10)*metres_per_stitch/metres_per_ball)', 'ceil(ceil(stitches_10cm*width_cm/10)*ceil(rows_10cm*length_cm/10)*metres_per_stitch/metres_per_ball)', '2'], ['area_m2', 'width_cm*length_cm/10000', 'width_cm*length_cm/10000', '0.3']]], 'download_plan': ['Data Plan Planner', 'Data Plan Planner with live calculations in your browser.', [('video_hours', 'Video hours', 2), ('mb_per_hour', 'Mb per hour', 900), ('calls_hours', 'Calls hours', 1), ('call_mb_per_hour', 'Call mb per hour', 500), ('plan_gb', 'Plan gb', 45), ('plan_days', 'Plan days', 28)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['video_mb_day', 'video_hours*mb_per_hour', 'video_hours*mb_per_hour', '1800'], ['call_mb_day', 'calls_hours*call_mb_per_hour', 'calls_hours*call_mb_per_hour', '500'], ['daily_gb', '(video_hours*mb_per_hour+calls_hours*call_mb_per_hour)/1000', '(video_hours*mb_per_hour+calls_hours*call_mb_per_hour)/1000', '2.3'], ['period_gb', '(video_hours*mb_per_hour+calls_hours*call_mb_per_hour)*plan_days/1000', '(video_hours*mb_per_hour+calls_hours*call_mb_per_hour)*plan_days/1000', '64.4'], ['days_lasting', 'plan_gb*1000/(video_hours*mb_per_hour+calls_hours*call_mb_per_hour)', 'plan_gb*1000/(video_hours*mb_per_hour+calls_hours*call_mb_per_hour)', '19.5652'], ['spare_gb', 'plan_gb-(video_hours*mb_per_hour+calls_hours*call_mb_per_hour)*plan_days/1000', 'plan_gb-(video_hours*mb_per_hour+calls_hours*call_mb_per_hour)*plan_days/1000', '-19.4']]], 'project_pert': ['PERT Estimator', 'PERT Estimator with live calculations in your browser.', [('optimistic', 'Optimistic', 8), ('likely', 'Likely', 12), ('pessimistic', 'Pessimistic', 22), ('team', 'Team', 4), ('hours_per_day', 'Hours per day', 6), ('day_cost', 'Day cost', 2500)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['expected_days', '(optimistic+4*likely+pessimistic)/6', '(optimistic+4*likely+pessimistic)/6', '13'], ['std_dev', '(pessimistic-optimistic)/6', '(pessimistic-optimistic)/6', '2.3333'], ['safe_days', '(optimistic+4*likely+pessimistic)/6+2*(pessimistic-optimistic)/6', '(optimistic+4*likely+pessimistic)/6+2*(pessimistic-optimistic)/6', '17.6667'], ['effort_hours', '(optimistic+4*likely+pessimistic)/6*team*hours_per_day', '(optimistic+4*likely+pessimistic)/6*team*hours_per_day', '312'], ['budget', '(optimistic+4*likely+pessimistic)/6*team*day_cost', '(optimistic+4*likely+pessimistic)/6*team*day_cost', '130000'], ['risk_budget', '((optimistic+4*likely+pessimistic)/6+2*(pessimistic-optimistic)/6)*team*day_cost', '((optimistic+4*likely+pessimistic)/6+2*(pessimistic-optimistic)/6)*team*day_cost', '176666.6667']]], 'fixed_deposit': ['Fixed Deposit Lab', 'Fixed Deposit Lab with live calculations in your browser.', [('principal', 'Principal', 100000), ('rate_pct', 'Rate pct', 7), ('years', 'Years', 3), ('tax_pct', 'Tax pct', 10), ('inflation_pct', 'Inflation pct', 5), ('per_year', 'Per year', 4)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['maturity', 'principal*(1+rate_pct/100/per_year)**(per_year*years)', 'principal*(1+rate_pct/100/per_year)**(per_year*years)', '123143.9315'], ['interest', 'principal*(1+rate_pct/100/per_year)**(per_year*years)-principal', 'principal*(1+rate_pct/100/per_year)**(per_year*years)-principal', '23143.9315'], ['tax', '(principal*(1+rate_pct/100/per_year)**(per_year*years)-principal)*tax_pct/100', '(principal*(1+rate_pct/100/per_year)**(per_year*years)-principal)*tax_pct/100', '2314.3931'], ['after_tax', 'principal+(principal*(1+rate_pct/100/per_year)**(per_year*years)-principal)*(1-tax_pct/100)', 'principal+(principal*(1+rate_pct/100/per_year)**(per_year*years)-principal)*(1-tax_pct/100)', '120829.5383'], ['effective_yield_pct', '((1+rate_pct/100/per_year)**per_year-1)*100', '((1+rate_pct/100/per_year)**per_year-1)*100', '7.1859'], ['todays_value', '(principal+(principal*(1+rate_pct/100/per_year)**(per_year*years)-principal)*(1-tax_pct/100))/(1+inflation_pct/100)**years', '(principal+(principal*(1+rate_pct/100/per_year)**(per_year*years)-principal)*(1-tax_pct/100))/(1+inflation_pct/100)**years', '104377.0982']]], 'card_debt': ['Card Debt Payoff', 'Card Debt Payoff with live calculations in your browser.', [('balance', 'Balance', 50000), ('apr_pct', 'Apr pct', 36), ('payment', 'Payment', 3000), ('min_pct', 'Min pct', 5), ('new_payment', 'New payment', 5000), ('limit', 'Limit', 100000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['monthly_interest', 'balance*apr_pct/1200', 'balance*apr_pct/1200', '1500'], ['months_to_clear', 'ceil(0-log(1-balance*apr_pct/1200/payment)/log(1+apr_pct/1200))', 'ceil(0-log(1-balance*apr_pct/1200/payment)/log(1+apr_pct/1200))', '24'], ['months_if_higher', 'ceil(0-log(1-balance*apr_pct/1200/new_payment)/log(1+apr_pct/1200))', 'ceil(0-log(1-balance*apr_pct/1200/new_payment)/log(1+apr_pct/1200))', '13'], ['interest_approx', 'payment*(0-log(1-balance*apr_pct/1200/payment)/log(1+apr_pct/1200))-balance', 'payment*(0-log(1-balance*apr_pct/1200/payment)/log(1+apr_pct/1200))-balance', '20349.3168'], ['minimum_due', 'balance*min_pct/100', 'balance*min_pct/100', '2500'], ['utilisation_pct', 'balance/limit*100', 'balance/limit*100', '50']]], 'stock_trade': ['Trade Position Sizer', 'Trade Position Sizer with live calculations in your browser.', [('capital', 'Capital', 200000), ('risk_pct', 'Risk pct', 1), ('entry', 'Entry', 500), ('stop', 'Stop', 480), ('target', 'Target', 560), ('fee_pct', 'Fee pct', 0.1)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['risk_amount', 'capital*risk_pct/100', 'capital*risk_pct/100', '2000'], ['shares', 'floor(capital*risk_pct/100/(entry-stop))', 'floor(capital*risk_pct/100/(entry-stop))', '100'], ['position_value', 'floor(capital*risk_pct/100/(entry-stop))*entry', 'floor(capital*risk_pct/100/(entry-stop))*entry', '50000'], ['reward_to_risk', '(target-entry)/(entry-stop)', '(target-entry)/(entry-stop)', '3'], ['net_profit_at_target', 'floor(capital*risk_pct/100/(entry-stop))*(target-entry-(entry+target)*fee_pct/100)', 'floor(capital*risk_pct/100/(entry-stop))*(target-entry-(entry+target)*fee_pct/100)', '5894'], ['breakeven_win_pct', '(entry-stop)/(target-stop)*100', '(entry-stop)/(target-stop)*100', '25']]], 'gold_loan': ['Gold Value and Loan', 'Gold Value and Loan with live calculations in your browser.', [('grams', 'Grams', 20), ('purity_karat', 'Purity karat', 22), ('rate_24k', 'Rate 24k', 7000), ('ltv_pct', 'Ltv pct', 75), ('loan_rate_pct', 'Loan rate pct', 12), ('months', 'Months', 12)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['fine_gold_g', 'grams*purity_karat/24', 'grams*purity_karat/24', '18.3333'], ['market_value', 'grams*purity_karat/24*rate_24k', 'grams*purity_karat/24*rate_24k', '128333.3333'], ['eligible_loan', 'grams*purity_karat/24*rate_24k*ltv_pct/100', 'grams*purity_karat/24*rate_24k*ltv_pct/100', '96250'], ['monthly_interest', 'grams*purity_karat/24*rate_24k*ltv_pct/100*loan_rate_pct/1200', 'grams*purity_karat/24*rate_24k*ltv_pct/100*loan_rate_pct/1200', '962.5'], ['total_repay', 'grams*purity_karat/24*rate_24k*ltv_pct/100*(1+loan_rate_pct*months/1200)', 'grams*purity_karat/24*rate_24k*ltv_pct/100*(1+loan_rate_pct*months/1200)', '107800'], ['purity_pct', 'purity_karat/24*100', 'purity_karat/24*100', '91.6667']]], 'transformer': ['Transformer Calculator', 'Transformer Calculator with live calculations in your browser.', [('primary_v', 'Primary v', 230), ('secondary_v', 'Secondary v', 12), ('load_a', 'Load a', 2), ('efficiency', 'Efficiency', 0.85), ('core_area_cm2', 'Core area cm2', 7), ('freq_hz', 'Freq hz', 50)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['turns_ratio', 'primary_v/secondary_v', 'primary_v/secondary_v', '19.1667'], ['secondary_va', 'secondary_v*load_a', 'secondary_v*load_a', '24'], ['primary_a', 'secondary_v*load_a/(efficiency*primary_v)', 'secondary_v*load_a/(efficiency*primary_v)', '0.1228'], ['turns_per_volt', '1/(4.44*freq_hz*1.0*core_area_cm2*1e-4)', '1/(4.44*freq_hz*1.0*core_area_cm2*1e-4)', '6.435'], ['primary_turns', 'ceil(primary_v/(4.44*freq_hz*core_area_cm2*1e-4))', 'ceil(primary_v/(4.44*freq_hz*core_area_cm2*1e-4))', '1481'], ['secondary_turns', 'ceil(secondary_v*1.05/(4.44*freq_hz*core_area_cm2*1e-4))', 'ceil(secondary_v*1.05/(4.44*freq_hz*core_area_cm2*1e-4))', '82']]], 'motor': ['Three Phase Motor', 'Three Phase Motor with live calculations in your browser.', [('power_kw', 'Power kw', 7.5), ('volts', 'Volts', 415), ('pf', 'Pf', 0.85), ('efficiency', 'Efficiency', 0.9), ('poles', 'Poles', 4), ('rpm', 'Rpm', 1440)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['input_kw', 'power_kw/efficiency', 'power_kw/efficiency', '8.3333'], ['full_load_a', 'power_kw*1000/(sqrt(3)*volts*pf*efficiency)', 'power_kw*1000/(sqrt(3)*volts*pf*efficiency)', '13.6393'], ['sync_rpm', '120*50/poles', '120*50/poles', '1500'], ['slip_pct', '(120*50/poles-rpm)/(120*50/poles)*100', '(120*50/poles-rpm)/(120*50/poles)*100', '4'], ['torque_nm', 'power_kw*1000/(2*pi*rpm/60)', 'power_kw*1000/(2*pi*rpm/60)', '49.7359'], ['starting_a_dol', '6*power_kw*1000/(sqrt(3)*volts*pf*efficiency)', '6*power_kw*1000/(sqrt(3)*volts*pf*efficiency)', '81.8356']]], 'heatsink': ['Heatsink Designer', 'Heatsink Designer with live calculations in your browser.', [('power_w', 'Power w', 10), ('ambient_c', 'Ambient c', 35), ('junction_max_c', 'Junction max c', 125), ('r_jc', 'R jc', 1.5), ('r_cs', 'R cs', 0.5), ('r_sa', 'R sa', 6)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['junction_c', 'ambient_c+power_w*(r_jc+r_cs+r_sa)', 'ambient_c+power_w*(r_jc+r_cs+r_sa)', '115'], ['margin_c', 'junction_max_c-ambient_c-power_w*(r_jc+r_cs+r_sa)', 'junction_max_c-ambient_c-power_w*(r_jc+r_cs+r_sa)', '10'], ['case_c', 'ambient_c+power_w*(r_cs+r_sa)', 'ambient_c+power_w*(r_cs+r_sa)', '100'], ['sink_c', 'ambient_c+power_w*r_sa', 'ambient_c+power_w*r_sa', '95'], ['required_r_sa', '(junction_max_c-ambient_c)/power_w-r_jc-r_cs', '(junction_max_c-ambient_c)/power_w-r_jc-r_cs', '7'], ['max_power_w', '(junction_max_c-ambient_c)/(r_jc+r_cs+r_sa)', '(junction_max_c-ambient_c)/(r_jc+r_cs+r_sa)', '11.25']]], 'compressor_air': ['Air Receiver Sizer', 'Air Receiver Sizer with live calculations in your browser.', [('demand_lps', 'Demand lps', 20), ('p_max_bar', 'P max bar', 8), ('p_min_bar', 'P min bar', 6), ('cycle_s', 'Cycle s', 60), ('compressor_lps', 'Compressor lps', 30), ('tank_l', 'Tank l', 500)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['receiver_l', 'demand_lps*cycle_s/(p_max_bar-p_min_bar)', 'demand_lps*cycle_s/(p_max_bar-p_min_bar)', '600'], ['stored_air_l', 'tank_l*(p_max_bar-p_min_bar)', 'tank_l*(p_max_bar-p_min_bar)', '1000'], ['buffer_seconds', 'tank_l*(p_max_bar-p_min_bar)/demand_lps', 'tank_l*(p_max_bar-p_min_bar)/demand_lps', '50'], ['load_pct', 'demand_lps/compressor_lps*100', 'demand_lps/compressor_lps*100', '66.6667'], ['fill_seconds', 'tank_l*(p_max_bar-p_min_bar)/(compressor_lps-demand_lps)', 'tank_l*(p_max_bar-p_min_bar)/(compressor_lps-demand_lps)', '100'], ['pressure_ratio', '(p_max_bar+1.013)/1.013', '(p_max_bar+1.013)/1.013', '8.8973']]], 'spring': ['Coil Spring Designer', 'Coil Spring Designer with live calculations in your browser.', [('wire_mm', 'Wire mm', 3), ('coil_mm', 'Coil mm', 25), ('active_coils', 'Active coils', 8), ('shear_gpa', 'Shear gpa', 79), ('force_n', 'Force n', 100), ('mass_kg', 'Mass kg', 1)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['index', 'coil_mm/wire_mm', 'coil_mm/wire_mm', '8.3333'], ['rate_n_per_mm', 'shear_gpa*1000*wire_mm**4/(8*coil_mm**3*active_coils)', 'shear_gpa*1000*wire_mm**4/(8*coil_mm**3*active_coils)', '6.399'], ['deflection_mm', 'force_n*8*coil_mm**3*active_coils/(shear_gpa*1000*wire_mm**4)', 'force_n*8*coil_mm**3*active_coils/(shear_gpa*1000*wire_mm**4)', '15.6274'], ['wahl_factor', '(4*coil_mm/wire_mm-1)/(4*coil_mm/wire_mm-4)+0.615*wire_mm/coil_mm', '(4*coil_mm/wire_mm-1)/(4*coil_mm/wire_mm-4)+0.615*wire_mm/coil_mm', '1.1761'], ['shear_stress_mpa', '8*force_n*coil_mm/(pi*wire_mm**3)*((4*coil_mm/wire_mm-1)/(4*coil_mm/wire_mm-4)+0.615*wire_mm/coil_mm)', '8*force_n*coil_mm/(pi*wire_mm**3)*((4*coil_mm/wire_mm-1)/(4*coil_mm/wire_mm-4)+0.615*wire_mm/coil_mm)', '277.3004'], ['natural_hz', 'sqrt(shear_gpa*1000000*wire_mm**4/(8*coil_mm**3*active_coils)/mass_kg)/(2*pi)', 'sqrt(shear_gpa*1000000*wire_mm**4/(8*coil_mm**3*active_coils)/mass_kg)/(2*pi)', '12.7314']]], 'cnc_cutting': ['CNC Cutting Data', 'CNC Cutting Data with live calculations in your browser.', [('diameter_mm', 'Diameter mm', 10), ('surface_speed', 'Surface speed', 120), ('flutes', 'Flutes', 4), ('chip_load', 'Chip load', 0.05), ('depth_mm', 'Depth mm', 5), ('width_mm', 'Width mm', 3)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['spindle_rpm', 'surface_speed*1000/(pi*diameter_mm)', 'surface_speed*1000/(pi*diameter_mm)', '3819.7186'], ['feed_mm_min', 'surface_speed*1000/(pi*diameter_mm)*flutes*chip_load', 'surface_speed*1000/(pi*diameter_mm)*flutes*chip_load', '763.9437'], ['removal_cm3_min', 'surface_speed*1000/(pi*diameter_mm)*flutes*chip_load*depth_mm*width_mm/1000', 'surface_speed*1000/(pi*diameter_mm)*flutes*chip_load*depth_mm*width_mm/1000', '11.4592'], ['engagement_pct', 'width_mm/diameter_mm*100', 'width_mm/diameter_mm*100', '30'], ['time_per_metre_min', '1000/(surface_speed*1000/(pi*diameter_mm)*flutes*chip_load)', '1000/(surface_speed*1000/(pi*diameter_mm)*flutes*chip_load)', '1.309'], ['power_kw_steel', 'surface_speed*1000/(pi*diameter_mm)*flutes*chip_load*depth_mm*width_mm*2000/60000000', 'surface_speed*1000/(pi*diameter_mm)*flutes*chip_load*depth_mm*width_mm*2000/60000000', '0.382']]], 'rainwater': ['Rainwater Harvesting', 'Rainwater Harvesting with live calculations in your browser.', [('roof_m2', 'Roof m2', 120), ('rain_mm', 'Rain mm', 1200), ('runoff', 'Runoff', 0.85), ('people', 'People', 4), ('use_lpd', 'Use lpd', 40), ('tank_l', 'Tank l', 10000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['annual_litres', 'roof_m2*rain_mm*runoff', 'roof_m2*rain_mm*runoff', '122400'], ['daily_average_l', 'roof_m2*rain_mm*runoff/365', 'roof_m2*rain_mm*runoff/365', '335.3425'], ['days_covered', 'roof_m2*rain_mm*runoff/(people*use_lpd)', 'roof_m2*rain_mm*runoff/(people*use_lpd)', '765'], ['tank_days', 'tank_l/(people*use_lpd)', 'tank_l/(people*use_lpd)', '62.5'], ['rain_to_fill_mm', 'tank_l/(roof_m2*runoff)', 'tank_l/(roof_m2*runoff)', '98.0392'], ['demand_met_pct', 'min(100,roof_m2*rain_mm*runoff/(people*use_lpd*365)*100)', 'min(100,roof_m2*rain_mm*runoff/(people*use_lpd*365)*100)', '100']]], 'compost': ['Compost Mixer', 'Compost Mixer with live calculations in your browser.', [('green_kg', 'Green kg', 10), ('brown_kg', 'Brown kg', 20), ('green_cn', 'Green cn', 20), ('brown_cn', 'Brown cn', 60), ('moisture_green', 'Moisture green', 80), ('moisture_brown', 'Moisture brown', 15)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['total_kg', 'green_kg+brown_kg', 'green_kg+brown_kg', '30'], ['mix_cn', '(green_kg*green_cn+brown_kg*brown_cn)/(green_kg+brown_kg)', '(green_kg*green_cn+brown_kg*brown_cn)/(green_kg+brown_kg)', '46.6667'], ['moisture_pct', '(green_kg*moisture_green+brown_kg*moisture_brown)/(green_kg+brown_kg)', '(green_kg*moisture_green+brown_kg*moisture_brown)/(green_kg+brown_kg)', '36.6667'], ['water_to_add_l', 'max(0,(55*(green_kg+brown_kg)-green_kg*moisture_green-brown_kg*moisture_brown)/45)', 'max(0,(55*(green_kg+brown_kg)-green_kg*moisture_green-brown_kg*moisture_brown)/45)', '12.2222'], ['finished_kg', '(green_kg+brown_kg)*0.4', '(green_kg+brown_kg)*0.4', '12'], ['brown_for_cn30', 'max(0,green_kg*(30-green_cn)/(brown_cn-30))', 'max(0,green_kg*(30-green_cn)/(brown_cn-30))', '3.3333']]], 'greenhouse': ['Greenhouse Climate', 'Greenhouse Climate with live calculations in your browser.', [('length_m', 'Length m', 20), ('width_m', 'Width m', 8), ('height_m', 'Height m', 3), ('air_changes', 'Air changes', 40), ('fan_m3h', 'Fan m3h', 8000), ('shade_pct', 'Shade pct', 50)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['floor_m2', 'length_m*width_m', 'length_m*width_m', '160'], ['volume_m3', 'length_m*width_m*height_m', 'length_m*width_m*height_m', '480'], ['airflow_m3h', 'length_m*width_m*height_m*air_changes', 'length_m*width_m*height_m*air_changes', '19200'], ['fans_needed', 'ceil(length_m*width_m*height_m*air_changes/fan_m3h)', 'ceil(length_m*width_m*height_m*air_changes/fan_m3h)', '3'], ['pad_area_m2', 'length_m*width_m*height_m*air_changes/3600/1.25', 'length_m*width_m*height_m*air_changes/3600/1.25', '4.2667'], ['shade_net_m2', 'length_m*width_m*1.15', 'length_m*width_m*1.15', '184']]], 'bakery': ["Baker's Percentage", "Baker's Percentage with live calculations in your browser.", [('flour_g', 'Flour g', 1000), ('water_pct', 'Water pct', 68), ('salt_pct', 'Salt pct', 2), ('yeast_pct', 'Yeast pct', 1), ('piece_g', 'Piece g', 400), ('bake_loss_pct', 'Bake loss pct', 12)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['water_g', 'flour_g*water_pct/100', 'flour_g*water_pct/100', '680'], ['salt_g', 'flour_g*salt_pct/100', 'flour_g*salt_pct/100', '20'], ['yeast_g', 'flour_g*yeast_pct/100', 'flour_g*yeast_pct/100', '10'], ['dough_g', 'flour_g*(1+(water_pct+salt_pct+yeast_pct)/100)', 'flour_g*(1+(water_pct+salt_pct+yeast_pct)/100)', '1710'], ['pieces', 'floor(flour_g*(1+(water_pct+salt_pct+yeast_pct)/100)/piece_g)', 'floor(flour_g*(1+(water_pct+salt_pct+yeast_pct)/100)/piece_g)', '4'], ['baked_piece_g', 'piece_g*(1-bake_loss_pct/100)', 'piece_g*(1-bake_loss_pct/100)', '352']]], 'running': ['Running Pace Lab', 'Running Pace Lab with live calculations in your browser.', [('distance_km', 'Distance km', 10), ('minutes', 'Minutes', 55), ('weight_kg', 'Weight kg', 70), ('target_km', 'Target km', 21.0975), ('stride_m', 'Stride m', 1.1), ('cadence', 'Cadence', 170)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['pace_min_km', 'minutes/distance_km', 'minutes/distance_km', '5.5'], ['speed_kmh', 'distance_km*60/minutes', 'distance_km*60/minutes', '10.9091'], ['predicted_min', 'minutes*(target_km/distance_km)**1.06', 'minutes*(target_km/distance_km)**1.06', '121.3522'], ['calories_est', 'distance_km*weight_kg*1.036', 'distance_km*weight_kg*1.036', '725.2'], ['steps', 'distance_km*1000/stride_m', 'distance_km*1000/stride_m', '9090.9091'], ['stride_from_cadence_m', 'distance_km*1000/(minutes*cadence)', 'distance_km*1000/(minutes*cadence)', '1.0695']]], 'swimming': ['Swim Session', 'Swim Session with live calculations in your browser.', [('pool_m', 'Pool m', 25), ('laps', 'Laps', 40), ('minutes', 'Minutes', 30), ('strokes_per_length', 'Strokes per length', 20), ('met', 'Met', 7), ('weight_kg', 'Weight kg', 70)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['distance_m', 'pool_m*laps', 'pool_m*laps', '1000'], ['pace_100m_s', 'minutes*60/(pool_m*laps)*100', 'minutes*60/(pool_m*laps)*100', '180'], ['speed_ms', 'pool_m*laps/(minutes*60)', 'pool_m*laps/(minutes*60)', '0.5556'], ['swolf', 'minutes*60/laps+strokes_per_length', 'minutes*60/laps+strokes_per_length', '65'], ['total_strokes', 'laps*strokes_per_length', 'laps*strokes_per_length', '800'], ['energy_kcal_est', 'met*weight_kg*minutes/60', 'met*weight_kg*minutes/60', '245']]], 'sleep_debt': ['Sleep Tracker Math', 'Sleep Tracker Math with live calculations in your browser.', [('need_h', 'Need h', 8), ('weekday_h', 'Weekday h', 6), ('weekend_h', 'Weekend h', 9), ('wake_hour', 'Wake hour', 7), ('awake_min', 'Awake min', 15), ('cycle_min', 'Cycle min', 90)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['weekly_sleep_h', '5*weekday_h+2*weekend_h', '5*weekday_h+2*weekend_h', '48'], ['weekly_debt_h', '7*need_h-5*weekday_h-2*weekend_h', '7*need_h-5*weekday_h-2*weekend_h', '8'], ['nightly_average_h', '(5*weekday_h+2*weekend_h)/7', '(5*weekday_h+2*weekend_h)/7', '6.8571'], ['social_jetlag_h', '(weekend_h-weekday_h)/2', '(weekend_h-weekday_h)/2', '1.5'], ['bedtime_hour_5_cycles', '(wake_hour+24-(5*cycle_min+awake_min)/60)%24', '(wake_hour+24-(5*cycle_min+awake_min)/60)%24', '23.25'], ['cycles_per_need', 'need_h*60/cycle_min', 'need_h*60/cycle_min', '5.3333']]], 'class_attendance': ['Attendance Planner', 'Attendance Planner with live calculations in your browser.', [('held', 'Held', 60), ('attended', 'Attended', 42), ('required_pct', 'Required pct', 75), ('remaining', 'Remaining', 30), ('per_week', 'Per week', 15), ('will_attend', 'Will attend', 25)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['current_pct', 'attended/held*100', 'attended/held*100', '70'], ['needed_in_remaining', 'max(0,ceil(required_pct/100*(held+remaining)-attended))', 'max(0,ceil(required_pct/100*(held+remaining)-attended))', '26'], ['can_miss', 'floor(attended+remaining-required_pct/100*(held+remaining))', 'floor(attended+remaining-required_pct/100*(held+remaining))', '4'], ['projected_pct', '(attended+will_attend)/(held+remaining)*100', '(attended+will_attend)/(held+remaining)*100', '74.4444'], ['straight_classes_needed', 'max(0,ceil((required_pct*held-100*attended)/(100-required_pct)))', 'max(0,ceil((required_pct*held-100*attended)/(100-required_pct)))', '12'], ['weeks_left', 'remaining/per_week', 'remaining/per_week', '2']]], 'reading_plan': ['Book Reading Plan', 'Book Reading Plan with live calculations in your browser.', [('pages', 'Pages', 450), ('read', 'Read', 120), ('words_per_page', 'Words per page', 280), ('wpm', 'Wpm', 230), ('days', 'Days', 14), ('books_per_year', 'Books per year', 24)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['pages_left', 'pages-read', 'pages-read', '330'], ['progress_pct', 'read/pages*100', 'read/pages*100', '26.6667'], ['pages_per_day', 'ceil((pages-read)/days)', 'ceil((pages-read)/days)', '24'], ['hours_left', '(pages-read)*words_per_page/wpm/60', '(pages-read)*words_per_page/wpm/60', '6.6957'], ['minutes_per_day', '(pages-read)*words_per_page/wpm/days', '(pages-read)*words_per_page/wpm/days', '28.6957'], ['days_per_book', '365/books_per_year', '365/books_per_year', '15.2083']]], 'moving': ['Moving Cost Planner', 'Moving Cost Planner with live calculations in your browser.', [('boxes', 'Boxes', 40), ('box_m3', 'Box m3', 0.08), ('furniture_m3', 'Furniture m3', 12), ('truck_m3', 'Truck m3', 18), ('rate_per_km', 'Rate per km', 45), ('distance_km', 'Distance km', 120)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['box_volume', 'boxes*box_m3', 'boxes*box_m3', '3.2'], ['total_volume', 'boxes*box_m3+furniture_m3', 'boxes*box_m3+furniture_m3', '15.2'], ['truck_trips', 'ceil((boxes*box_m3+furniture_m3)/truck_m3)', 'ceil((boxes*box_m3+furniture_m3)/truck_m3)', '1'], ['fill_pct', '(boxes*box_m3+furniture_m3)/(truck_m3*ceil((boxes*box_m3+furniture_m3)/truck_m3))*100', '(boxes*box_m3+furniture_m3)/(truck_m3*ceil((boxes*box_m3+furniture_m3)/truck_m3))*100', '84.4444'], ['transport_cost', 'ceil((boxes*box_m3+furniture_m3)/truck_m3)*distance_km*rate_per_km', 'ceil((boxes*box_m3+furniture_m3)/truck_m3)*distance_km*rate_per_km', '5400'], ['loading_hours', '(boxes*box_m3+furniture_m3)/4', '(boxes*box_m3+furniture_m3)/4', '3.8']]], 'depreciation': ['Asset Depreciation', 'Asset Depreciation with live calculations in your browser.', [('cost', 'Cost', 100000), ('salvage', 'Salvage', 10000), ('life_years', 'Life years', 5), ('year', 'Year', 2), ('wdv_pct', 'Wdv pct', 25), ('units_total', 'Units total', 50000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['straight_line', '(cost-salvage)/life_years', '(cost-salvage)/life_years', '18000'], ['book_value_sl', 'cost-(cost-salvage)/life_years*year', 'cost-(cost-salvage)/life_years*year', '64000'], ['wdv_this_year', 'cost*(1-wdv_pct/100)**(year-1)*wdv_pct/100', 'cost*(1-wdv_pct/100)**(year-1)*wdv_pct/100', '18750'], ['book_value_wdv', 'cost*(1-wdv_pct/100)**year', 'cost*(1-wdv_pct/100)**year', '56250'], ['sum_of_years', '(cost-salvage)*(life_years-year+1)/(life_years*(life_years+1)/2)', '(cost-salvage)*(life_years-year+1)/(life_years*(life_years+1)/2)', '24000'], ['per_unit', '(cost-salvage)/units_total', '(cost-salvage)/units_total', '1.8']]], 'currency_trip': ['Travel Money', 'Travel Money with live calculations in your browser.', [('home_amount', 'Home amount', 50000), ('rate', 'Rate', 0.012), ('fee_pct', 'Fee pct', 2.5), ('daily_spend', 'Daily spend', 80), ('days', 'Days', 6), ('back_rate', 'Back rate', 80)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['fee', 'home_amount*fee_pct/100', 'home_amount*fee_pct/100', '1250'], ['foreign_received', 'home_amount*(1-fee_pct/100)*rate', 'home_amount*(1-fee_pct/100)*rate', '585'], ['trip_need', 'daily_spend*days', 'daily_spend*days', '480'], ['leftover', 'home_amount*(1-fee_pct/100)*rate-daily_spend*days', 'home_amount*(1-fee_pct/100)*rate-daily_spend*days', '105'], ['leftover_home', '(home_amount*(1-fee_pct/100)*rate-daily_spend*days)*back_rate', '(home_amount*(1-fee_pct/100)*rate-daily_spend*days)*back_rate', '8400'], ['home_needed', 'daily_spend*days/rate/(1-fee_pct/100)', 'daily_spend*days/rate/(1-fee_pct/100)', '41025.641']]], 'call_center': ['Call Center Staffing', 'Call Center Staffing with live calculations in your browser.', [('calls_per_hour', 'Calls per hour', 200), ('aht_s', 'Aht s', 300), ('occupancy_pct', 'Occupancy pct', 85), ('shrinkage_pct', 'Shrinkage pct', 30), ('agent_cost', 'Agent cost', 150), ('shift_h', 'Shift h', 8)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['traffic_erlangs', 'calls_per_hour*aht_s/3600', 'calls_per_hour*aht_s/3600', '16.6667'], ['agents_on_phone', 'ceil(calls_per_hour*aht_s/3600/(occupancy_pct/100))', 'ceil(calls_per_hour*aht_s/3600/(occupancy_pct/100))', '20'], ['agents_rostered', 'ceil(calls_per_hour*aht_s/3600/(occupancy_pct/100)/(1-shrinkage_pct/100))', 'ceil(calls_per_hour*aht_s/3600/(occupancy_pct/100)/(1-shrinkage_pct/100))', '29'], ['calls_per_agent_hour', '3600/aht_s*occupancy_pct/100', '3600/aht_s*occupancy_pct/100', '10.2'], ['shift_cost', 'ceil(calls_per_hour*aht_s/3600/(occupancy_pct/100)/(1-shrinkage_pct/100))*agent_cost*shift_h', 'ceil(calls_per_hour*aht_s/3600/(occupancy_pct/100)/(1-shrinkage_pct/100))*agent_cost*shift_h', '34800'], ['cost_per_call', 'ceil(calls_per_hour*aht_s/3600/(occupancy_pct/100)/(1-shrinkage_pct/100))*agent_cost/calls_per_hour', 'ceil(calls_per_hour*aht_s/3600/(occupancy_pct/100)/(1-shrinkage_pct/100))*agent_cost/calls_per_hour', '21.75']]], 'sample_size': ['Survey Sample Size', 'Survey Sample Size with live calculations in your browser.', [('population', 'Population', 10000), ('z', 'Z', 1.96), ('margin_pct', 'Margin pct', 5), ('proportion', 'Proportion', 0.5), ('response_pct', 'Response pct', 30), ('cost_each', 'Cost each', 20)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['infinite_sample', 'ceil(z**2*proportion*(1-proportion)/(margin_pct/100)**2)', 'ceil(z**2*proportion*(1-proportion)/(margin_pct/100)**2)', '385'], ['adjusted_sample', 'ceil(z**2*proportion*(1-proportion)/(margin_pct/100)**2/(1+(z**2*proportion*(1-proportion)/(margin_pct/100)**2-1)/population))', 'ceil(z**2*proportion*(1-proportion)/(margin_pct/100)**2/(1+(z**2*proportion*(1-proportion)/(margin_pct/100)**2-1)/population))', '370'], ['invites', 'ceil(ceil(z**2*proportion*(1-proportion)/(margin_pct/100)**2/(1+(z**2*proportion*(1-proportion)/(margin_pct/100)**2-1)/population))/(response_pct/100))', 'ceil(ceil(z**2*proportion*(1-proportion)/(margin_pct/100)**2/(1+(z**2*proportion*(1-proportion)/(margin_pct/100)**2-1)/population))/(response_pct/100))', '1234'], ['budget', 'ceil(z**2*proportion*(1-proportion)/(margin_pct/100)**2/(1+(z**2*proportion*(1-proportion)/(margin_pct/100)**2-1)/population))*cost_each', 'ceil(z**2*proportion*(1-proportion)/(margin_pct/100)**2/(1+(z**2*proportion*(1-proportion)/(margin_pct/100)**2-1)/population))*cost_each', '7400'], ['sampled_pct', 'ceil(z**2*proportion*(1-proportion)/(margin_pct/100)**2/(1+(z**2*proportion*(1-proportion)/(margin_pct/100)**2-1)/population))/population*100', 'ceil(z**2*proportion*(1-proportion)/(margin_pct/100)**2/(1+(z**2*proportion*(1-proportion)/(margin_pct/100)**2-1)/population))/population*100', '3.7'], ['standard_error_pct', 'margin_pct/z', 'margin_pct/z', '2.551']]], 'raid': ['RAID Storage Planner', 'RAID Storage Planner with live calculations in your browser.', [('disks', 'Disks', 6), ('size_tb', 'Size tb', 4), ('iops', 'Iops', 150), ('read_pct', 'Read pct', 70), ('rebuild_mbps', 'Rebuild mbps', 100), ('price', 'Price', 8000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['raid0_tb', 'disks*size_tb', 'disks*size_tb', '24'], ['raid5_tb', '(disks-1)*size_tb', '(disks-1)*size_tb', '20'], ['raid6_tb', '(disks-2)*size_tb', '(disks-2)*size_tb', '16'], ['raid10_tb', 'disks/2*size_tb', 'disks/2*size_tb', '12'], ['raid5_iops', 'disks*iops/(read_pct/100+4*(1-read_pct/100))', 'disks*iops/(read_pct/100+4*(1-read_pct/100))', '473.6842'], ['rebuild_hours', 'size_tb*1000000/rebuild_mbps/3600', 'size_tb*1000000/rebuild_mbps/3600', '11.1111']]], 'subnet': ['Subnet Sizer', 'Subnet Sizer with live calculations in your browser.', [('prefix', 'Prefix', 24), ('hosts_needed', 'Hosts needed', 50), ('new_prefix', 'New prefix', 26), ('sites', 'Sites', 5), ('reserved', 'Reserved', 5), ('growth_pct', 'Growth pct', 40)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['addresses', '2**(32-prefix)', '2**(32-prefix)', '256'], ['usable', '2**(32-prefix)-2', '2**(32-prefix)-2', '254'], ['fit_prefix', '32-ceil(log(hosts_needed+2)/log(2))', '32-ceil(log(hosts_needed+2)/log(2))', '26'], ['child_subnets', '2**(new_prefix-prefix)', '2**(new_prefix-prefix)', '4'], ['cloud_usable', '2**(32-prefix)-reserved', '2**(32-prefix)-reserved', '251'], ['hosts_after_growth', 'ceil(hosts_needed*(1+growth_pct/100))', 'ceil(hosts_needed*(1+growth_pct/100))', '70']]], 'cache': ['Cache Effect', 'Cache Effect with live calculations in your browser.', [('requests', 'Requests', 1000), ('hit_pct', 'Hit pct', 90), ('cache_ms', 'Cache ms', 2), ('db_ms', 'Db ms', 50), ('object_kb', 'Object kb', 4), ('objects', 'Objects', 500000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['average_ms', 'hit_pct/100*cache_ms+(1-hit_pct/100)*db_ms', 'hit_pct/100*cache_ms+(1-hit_pct/100)*db_ms', '6.8'], ['speedup', 'db_ms/(hit_pct/100*cache_ms+(1-hit_pct/100)*db_ms)', 'db_ms/(hit_pct/100*cache_ms+(1-hit_pct/100)*db_ms)', '7.3529'], ['db_rps', 'requests*(1-hit_pct/100)', 'requests*(1-hit_pct/100)', '100'], ['hits_per_s', 'requests*hit_pct/100', 'requests*hit_pct/100', '900'], ['memory_gb', 'objects*object_kb*1.2/1000000', 'objects*object_kb*1.2/1000000', '2.4'], ['time_saved_s_per_s', 'requests*hit_pct/100*(db_ms-cache_ms)/1000', 'requests*hit_pct/100*(db_ms-cache_ms)/1000', '43.2']]], 'llm_cost': ['AI Token Budget', 'AI Token Budget with live calculations in your browser.', [('requests_day', 'Requests day', 1000), ('input_tokens', 'Input tokens', 1500), ('output_tokens', 'Output tokens', 400), ('input_price', 'Input price', 3), ('output_price', 'Output price', 15), ('days', 'Days', 30)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['input_million_day', 'requests_day*input_tokens/1000000', 'requests_day*input_tokens/1000000', '1.5'], ['output_million_day', 'requests_day*output_tokens/1000000', 'requests_day*output_tokens/1000000', '0.4'], ['daily_cost', 'requests_day*(input_tokens*input_price+output_tokens*output_price)/1000000', 'requests_day*(input_tokens*input_price+output_tokens*output_price)/1000000', '10.5'], ['monthly_cost', 'requests_day*(input_tokens*input_price+output_tokens*output_price)/1000000*days', 'requests_day*(input_tokens*input_price+output_tokens*output_price)/1000000*days', '315'], ['cost_per_request', '(input_tokens*input_price+output_tokens*output_price)/1000000', '(input_tokens*input_price+output_tokens*output_price)/1000000', '0.0105'], ['output_share_pct', 'output_tokens*output_price/(input_tokens*input_price+output_tokens*output_price)*100', 'output_tokens*output_price/(input_tokens*input_price+output_tokens*output_price)*100', '57.1429']]], 'screen': ['Screen and Viewing', 'Screen and Viewing with live calculations in your browser.', [('width_px', 'Width px', 2560), ('height_px', 'Height px', 1440), ('diagonal_in', 'Diagonal in', 27), ('distance_cm', 'Distance cm', 70), ('scale_pct', 'Scale pct', 125), ('refresh', 'Refresh', 144)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['ppi', 'sqrt(width_px**2+height_px**2)/diagonal_in', 'sqrt(width_px**2+height_px**2)/diagonal_in', '108.7855'], ['screen_width_cm', 'diagonal_in*2.54*width_px/sqrt(width_px**2+height_px**2)', 'diagonal_in*2.54*width_px/sqrt(width_px**2+height_px**2)', '59.7727'], ['horizontal_fov_deg', '2*atan(diagonal_in*2.54*width_px/sqrt(width_px**2+height_px**2)/2/distance_cm)*180/pi', '2*atan(diagonal_in*2.54*width_px/sqrt(width_px**2+height_px**2)/2/distance_cm)*180/pi', '46.2399'], ['effective_width_px', 'width_px/(scale_pct/100)', 'width_px/(scale_pct/100)', '2048'], ['frame_ms', '1000/refresh', '1000/refresh', '6.9444'], ['data_gbps_8bit', 'width_px*height_px*refresh*24/1000000000', 'width_px*height_px*refresh*24/1000000000', '12.7402']]], 'music_math': ['Music Producer Math', 'Music Producer Math with live calculations in your browser.', [('bpm', 'Bpm', 120), ('semitones', 'Semitones', 7), ('base_hz', 'Base hz', 440), ('bars', 'Bars', 32), ('beats_per_bar', 'Beats per bar', 4), ('sample_rate', 'Sample rate', 48000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['beat_ms', '60000/bpm', '60000/bpm', '500'], ['eighth_delay_ms', '30000/bpm', '30000/bpm', '250'], ['dotted_delay_ms', '45000/bpm', '45000/bpm', '375'], ['note_hz', 'base_hz*2**(semitones/12)', 'base_hz*2**(semitones/12)', '659.2551'], ['song_seconds', 'bars*beats_per_bar*60/bpm', 'bars*beats_per_bar*60/bpm', '64'], ['samples_per_beat', 'sample_rate*60/bpm', 'sample_rate*60/bpm', '24000']]], 'pool': ['Swimming Pool Care', 'Swimming Pool Care with live calculations in your browser.', [('length_m', 'Length m', 8), ('width_m', 'Width m', 4), ('depth_m', 'Depth m', 1.5), ('pump_m3h', 'Pump m3h', 12), ('chlorine_ppm', 'Chlorine ppm', 1), ('target_ppm', 'Target ppm', 3)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['volume_l', 'length_m*width_m*depth_m*1000', 'length_m*width_m*depth_m*1000', '48000'], ['turnover_h', 'length_m*width_m*depth_m/pump_m3h', 'length_m*width_m*depth_m/pump_m3h', '4'], ['chlorine_g', '(target_ppm-chlorine_ppm)*length_m*width_m*depth_m', '(target_ppm-chlorine_ppm)*length_m*width_m*depth_m', '96'], ['granules_65pct_g', '(target_ppm-chlorine_ppm)*length_m*width_m*depth_m/0.65', '(target_ppm-chlorine_ppm)*length_m*width_m*depth_m/0.65', '147.6923'], ['surface_m2', 'length_m*width_m', 'length_m*width_m', '32'], ['bathers_max', 'floor(length_m*width_m/2.5)', 'floor(length_m*width_m/2.5)', '12']]], 'curtain': ['Curtain Fabric', 'Curtain Fabric with live calculations in your browser.', [('window_w', 'Window w', 180), ('window_h', 'Window h', 150), ('fullness', 'Fullness', 2), ('fabric_w', 'Fabric w', 137), ('hem_cm', 'Hem cm', 25), ('price_m', 'Price m', 300)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['finished_width', 'window_w*fullness', 'window_w*fullness', '360'], ['fabric_drops', 'ceil(window_w*fullness/fabric_w)', 'ceil(window_w*fullness/fabric_w)', '3'], ['cut_length', 'window_h+hem_cm', 'window_h+hem_cm', '175'], ['fabric_m', 'ceil(window_w*fullness/fabric_w)*(window_h+hem_cm)/100', 'ceil(window_w*fullness/fabric_w)*(window_h+hem_cm)/100', '5.25'], ['cost', 'ceil(window_w*fullness/fabric_w)*(window_h+hem_cm)/100*price_m', 'ceil(window_w*fullness/fabric_w)*(window_h+hem_cm)/100*price_m', '1575'], ['rings', 'ceil(window_w/12)+1', 'ceil(window_w/12)+1', '16']]], 'garden_soil': ['Raised Bed Garden', 'Raised Bed Garden with live calculations in your browser.', [('length_m', 'Length m', 3), ('width_m', 'Width m', 1.2), ('depth_cm', 'Depth cm', 30), ('spacing_cm', 'Spacing cm', 30), ('bag_l', 'Bag l', 50), ('compost_pct', 'Compost pct', 30)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['bed_area', 'length_m*width_m', 'length_m*width_m', '3.6'], ['soil_l', 'length_m*width_m*depth_cm*10', 'length_m*width_m*depth_cm*10', '1080'], ['bags', 'ceil(length_m*width_m*depth_cm*10/bag_l)', 'ceil(length_m*width_m*depth_cm*10/bag_l)', '22'], ['compost_l', 'length_m*width_m*depth_cm*10*compost_pct/100', 'length_m*width_m*depth_cm*10*compost_pct/100', '324'], ['plants', 'floor(length_m*100/spacing_cm)*floor(width_m*100/spacing_cm)', 'floor(length_m*100/spacing_cm)*floor(width_m*100/spacing_cm)', '40'], ['daily_water_l', 'length_m*width_m*5', 'length_m*width_m*5', '18']]], 'shipping_box': ['Parcel Charge', 'Parcel Charge with live calculations in your browser.', [('length_cm', 'Length cm', 40), ('width_cm', 'Width cm', 30), ('height_cm', 'Height cm', 25), ('actual_kg', 'Actual kg', 4), ('divisor', 'Divisor', 5000), ('rate_kg', 'Rate kg', 70)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['volume_l', 'length_cm*width_cm*height_cm/1000', 'length_cm*width_cm*height_cm/1000', '30'], ['volumetric_kg', 'length_cm*width_cm*height_cm/divisor', 'length_cm*width_cm*height_cm/divisor', '6'], ['chargeable_kg', 'ceil(max(actual_kg,length_cm*width_cm*height_cm/divisor)*2)/2', 'ceil(max(actual_kg,length_cm*width_cm*height_cm/divisor)*2)/2', '6'], ['freight', 'ceil(max(actual_kg,length_cm*width_cm*height_cm/divisor)*2)/2*rate_kg', 'ceil(max(actual_kg,length_cm*width_cm*height_cm/divisor)*2)/2*rate_kg', '420'], ['density_kg_m3', 'actual_kg/(length_cm*width_cm*height_cm/1000000)', 'actual_kg/(length_cm*width_cm*height_cm/1000000)', '133.3333'], ['girth_cm', 'length_cm+2*(width_cm+height_cm)', 'length_cm+2*(width_cm+height_cm)', '150']]], 'workshop_wood': ['Lumber Estimator', 'Lumber Estimator with live calculations in your browser.', [('length_ft', 'Length ft', 8), ('width_in', 'Width in', 6), ('thickness_in', 'Thickness in', 1), ('boards', 'Boards', 20), ('price_bf', 'Price bf', 250), ('waste_pct', 'Waste pct', 15)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['board_feet_each', 'length_ft*width_in*thickness_in/12', 'length_ft*width_in*thickness_in/12', '4'], ['total_board_feet', 'length_ft*width_in*thickness_in/12*boards', 'length_ft*width_in*thickness_in/12*boards', '80'], ['with_waste', 'length_ft*width_in*thickness_in/12*boards*(1+waste_pct/100)', 'length_ft*width_in*thickness_in/12*boards*(1+waste_pct/100)', '92'], ['cost', 'length_ft*width_in*thickness_in/12*boards*(1+waste_pct/100)*price_bf', 'length_ft*width_in*thickness_in/12*boards*(1+waste_pct/100)*price_bf', '23000'], ['volume_m3', 'length_ft*width_in*thickness_in/12*boards*0.002359737', 'length_ft*width_in*thickness_in/12*boards*0.002359737', '0.1888'], ['coverage_sqft', 'length_ft*width_in/12*boards', 'length_ft*width_in/12*boards', '80']]], 'time_value': ['Meeting Cost', 'Meeting Cost with live calculations in your browser.', [('people', 'People', 8), ('avg_salary_month', 'Avg salary month', 60000), ('minutes', 'Minutes', 60), ('per_week', 'Per week', 3), ('work_hours_month', 'Work hours month', 176), ('focus_loss_min', 'Focus loss min', 15)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['hourly_per_person', 'avg_salary_month/work_hours_month', 'avg_salary_month/work_hours_month', '340.9091'], ['meeting_cost', 'people*avg_salary_month/work_hours_month*minutes/60', 'people*avg_salary_month/work_hours_month*minutes/60', '2727.2727'], ['weekly_cost', 'people*avg_salary_month/work_hours_month*minutes/60*per_week', 'people*avg_salary_month/work_hours_month*minutes/60*per_week', '8181.8182'], ['yearly_cost', 'people*avg_salary_month/work_hours_month*minutes/60*per_week*48', 'people*avg_salary_month/work_hours_month*minutes/60*per_week*48', '392727.2727'], ['person_hours_week', 'people*minutes*per_week/60', 'people*minutes*per_week/60', '24'], ['true_hours_week', 'people*(minutes+focus_loss_min)*per_week/60', 'people*(minutes+focus_loss_min)*per_week/60', '30']]], 'carbon': ['Home Carbon Footprint', 'Home Carbon Footprint with live calculations in your browser.', [('power_kwh', 'Power kwh', 250), ('lpg_kg', 'Lpg kg', 14), ('car_km', 'Car km', 500), ('bus_km', 'Bus km', 200), ('flights_h', 'Flights h', 0.5), ('people', 'People', 4)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, atan', 'const {ceil,floor,log,log10,max,min,sqrt,sin,cos,atan}=Math,pi=Math.PI;', [['power_kg', 'power_kwh*0.7', 'power_kwh*0.7', '175'], ['cooking_kg', 'lpg_kg*2.98', 'lpg_kg*2.98', '41.72'], ['car_kg', 'car_km*0.17', 'car_km*0.17', '85'], ['bus_kg', 'bus_km*0.08', 'bus_km*0.08', '16'], ['monthly_total', 'power_kwh*0.7+lpg_kg*2.98+car_km*0.17+bus_km*0.08+flights_h*90', 'power_kwh*0.7+lpg_kg*2.98+car_km*0.17+bus_km*0.08+flights_h*90', '362.72'], ['per_person_year', '(power_kwh*0.7+lpg_kg*2.98+car_km*0.17+bus_km*0.08+flights_h*90)*12/people', '(power_kwh*0.7+lpg_kg*2.98+car_km*0.17+bus_km*0.08+flights_h*90)*12/people', '1088.16']]]}


ENG2 = {'signal_sampling': ['Signal Sampling Designer', 'Nyquist, ADC resolution, SNR and FFT bin width.', [('fs', 'Sample rate Hz', 48000), ('f', 'Signal Hz', 7000), ('bits', 'ADC bits', 16), ('vref', 'Vref V', 3.3), ('n', 'FFT points', 1024), ('secs', 'Seconds', 10)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['nyquist_hz', 'fs/2', 'fs/2', '24000.0'], ['oversampling', 'fs/(2*f)', 'fs/(2*f)', '3.4286'], ['resolution_uv', 'vref/2**bits*1e6', 'vref/2**bits*1e6', '50.354'], ['snr_db', '6.02*bits+1.76', '6.02*bits+1.76', '98.08'], ['fft_bin_hz', 'fs/n', 'fs/n', '46.875'], ['data_mb', 'fs*bits/8*secs/1e6', 'fs*bits/8*secs/1e6', '0.96']]], 'rlc_resonance': ['RLC Resonance', 'Resonant frequency, Q, bandwidth and damping of a series RLC.', [('r', 'Resistance ohm', 10), ('l_mh', 'Inductor mH', 10), ('c_uf', 'Capacitor uF', 1), ('vin', 'Vin V', 5)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['f0_hz', '1/(2*pi*sqrt(l_mh*1e-3*c_uf*1e-6))', '1/(2*pi*sqrt(l_mh*1e-3*c_uf*1e-6))', '1591.5494'], ['q_factor', 'sqrt(l_mh*1e-3/(c_uf*1e-6))/r', 'sqrt(l_mh*1e-3/(c_uf*1e-6))/r', '10.0'], ['bandwidth_hz', 'r/(2*pi*l_mh*1e-3)', 'r/(2*pi*l_mh*1e-3)', '159.1549'], ['z0_ohm', 'sqrt(l_mh*1e-3/(c_uf*1e-6))', 'sqrt(l_mh*1e-3/(c_uf*1e-6))', '100.0'], ['vc_at_resonance', 'vin*sqrt(l_mh*1e-3/(c_uf*1e-6))/r', 'vin*sqrt(l_mh*1e-3/(c_uf*1e-6))/r', '50.0'], ['damping_ratio', 'r/2*sqrt(c_uf*1e-6/(l_mh*1e-3))', 'r/2*sqrt(c_uf*1e-6/(l_mh*1e-3))', '0.05']]], 'opamp_stage': ['Op-Amp Stage', 'Inverting and non-inverting gain, output swing and bandwidth.', [('rf', 'Rf kohm', 100), ('rin', 'Rin kohm', 10), ('vin', 'Vin mV', 100), ('vcc', 'Supply V', 12), ('gbw', 'GBW MHz', 1)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['inverting_gain', '-rf/rin', '-rf/rin', '-10.0'], ['noninverting_gain', '1+rf/rin', '1+rf/rin', '11.0'], ['out_mv_inverting', '-rf/rin*vin', '-rf/rin*vin', '-1000.0'], ['out_mv_noninverting', '(1+rf/rin)*vin', '(1+rf/rin)*vin', '1100.0'], ['bandwidth_khz', 'gbw*1000/(1+rf/rin)', 'gbw*1000/(1+rf/rin)', '90.9091'], ['clips', "'yes' if abs((1+rf/rin)*vin)/1000>vcc else 'no'", "abs((1+rf/rin)*vin)/1000>vcc?'yes':'no'", 'no']]], 'pid_tuning': ['PID Tuning (Ziegler-Nichols)', 'P, PI and PID settings from ultimate gain and period.', [('ku', 'Ultimate gain', 8), ('tu', 'Ultimate period s', 2)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['p_kp', '0.5*ku', '0.5*ku', '4.0'], ['pi_kp', '0.45*ku', '0.45*ku', '3.6'], ['pi_ti', 'tu/1.2', 'tu/1.2', '1.6667'], ['pid_kp', '0.6*ku', '0.6*ku', '4.8'], ['pid_ti', 'tu/2', 'tu/2', '1.0'], ['pid_td', 'tu/8', 'tu/8', '0.25']]], 'heat_engine': ['Heat Engine and Refrigerator', 'Carnot limits, COP and second-law efficiency.', [('th', 'Hot K', 600), ('tc', 'Cold K', 300), ('qh', 'Heat in kW', 100), ('eff', 'Actual efficiency pct', 30)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['carnot_eff_pct', '(1-tc/th)*100', '(1-tc/th)*100', '50.0'], ['max_work_kw', 'qh*(1-tc/th)', 'qh*(1-tc/th)', '50.0'], ['rejected_kw', 'qh*tc/th', 'qh*tc/th', '50.0'], ['cop_fridge', 'tc/(th-tc)', 'tc/(th-tc)', '1.0'], ['cop_heatpump', 'th/(th-tc)', 'th/(th-tc)', '2.0'], ['second_law_eff_pct', 'eff/((1-tc/th)*100)*100', 'eff/((1-tc/th)*100)*100', '60.0']]], 'column_buckling': ['Column Buckling (Euler)', 'Critical load, slenderness and whether buckling or yielding governs.', [('e_gpa', 'E GPa', 200), ('i_cm4', 'I cm4', 100), ('l_m', 'Length m', 3), ('k', 'End factor K', 1), ('area_cm2', 'Area cm2', 20), ('fy', 'Yield MPa', 250)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['pcr_kn', 'pi**2*e_gpa*1e9*i_cm4*1e-8/(k*l_m)**2/1000', 'pi**2*e_gpa*1e9*i_cm4*1e-8/(k*l_m)**2/1000', '219.3245'], ['radius_cm', 'sqrt(i_cm4/area_cm2)', 'sqrt(i_cm4/area_cm2)', '2.2361'], ['slenderness', 'k*l_m/(sqrt(i_cm4/area_cm2)/100)', 'k*l_m/(sqrt(i_cm4/area_cm2)/100)', '134.1641'], ['critical_stress_mpa', 'pi**2*e_gpa*1000/(k*l_m/(sqrt(i_cm4/area_cm2)/100))**2', 'pi**2*e_gpa*1000/(k*l_m/(sqrt(i_cm4/area_cm2)/100))**2', '109.6623'], ['yield_load_kn', 'fy*area_cm2*0.1', 'fy*area_cm2*0.1', '500.0'], ['governs', "'buckling' if pi**2*e_gpa*1e9*i_cm4*1e-8/(k*l_m)**2/1000<fy*area_cm2*0.1 else 'yielding'", "pi**2*e_gpa*1e9*i_cm4*1e-8/(k*l_m)**2/1000<fy*area_cm2*0.1?'buckling':'yielding'", 'buckling']]], 'reliability_calc': ['Reliability and Availability', 'MTBF, mission reliability, availability and redundancy.', [('mtbf_h', 'MTBF hours', 10000), ('t', 'Mission hours', 1000), ('mttr', 'MTTR hours', 8), ('n', 'Units', 3)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['reliability_pct', 'exp(-t/mtbf_h)*100', 'exp(-t/mtbf_h)*100', '90.4837'], ['failure_rate_fit', '1e9/mtbf_h', '1e9/mtbf_h', '100000.0'], ['availability_pct', 'mtbf_h/(mtbf_h+mttr)*100', 'mtbf_h/(mtbf_h+mttr)*100', '99.9201'], ['parallel_reliability_pct', '(1-(1-exp(-t/mtbf_h))**n)*100', '(1-(1-exp(-t/mtbf_h))**n)*100', '99.9138'], ['series_reliability_pct', 'exp(-t/mtbf_h)**n*100', 'exp(-t/mtbf_h)**n*100', '74.0818'], ['failures_per_year', '8760/mtbf_h', '8760/mtbf_h', '0.876']]], 'littles_law': ["Little's Law Staffing", 'Work in system, utilisation and queue length from arrival and service times.', [('lam', 'Arrivals per hour', 120), ('w_min', 'Time in system min', 15), ('s_min', 'Service min', 6), ('servers', 'Servers', 15)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['in_system', 'lam*w_min/60', 'lam*w_min/60', '30.0'], ['offered_erlangs', 'lam*s_min/60', 'lam*s_min/60', '12.0'], ['utilisation_pct', 'lam*s_min/60/servers*100', 'lam*s_min/60/servers*100', '80.0'], ['wait_min', 'w_min-s_min', 'w_min-s_min', '9'], ['in_queue', 'lam*(w_min-s_min)/60', 'lam*(w_min-s_min)/60', '18.0'], ['throughput_day', 'lam*24', 'lam*24', '2880']]], 'tcp_throughput': ['TCP Throughput Estimator', 'Window, loss (Mathis) and link limits on throughput.', [('rtt_ms', 'RTT ms', 40), ('loss_pct', 'Loss pct', 0.1), ('mss', 'MSS bytes', 1460), ('window_kb', 'Window KB', 64), ('bw_mbps', 'Link Mbps', 100)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['window_limited_mbps', 'window_kb*8/rtt_ms', 'window_kb*8/rtt_ms', '12.8'], ['mathis_mbps', 'mss*8/(rtt_ms/1000)*1.22/sqrt(loss_pct/100)/1e6', 'mss*8/(rtt_ms/1000)*1.22/sqrt(loss_pct/100)/1e6', '11.2653'], ['bdp_kb', 'bw_mbps*rtt_ms/8', 'bw_mbps*rtt_ms/8', '500.0'], ['effective_mbps', 'min(bw_mbps,window_kb*8/rtt_ms,mss*8/(rtt_ms/1000)*1.22/sqrt(loss_pct/100)/1e6)', 'min(bw_mbps,window_kb*8/rtt_ms,mss*8/(rtt_ms/1000)*1.22/sqrt(loss_pct/100)/1e6)', '11.2653'], ['link_use_pct', 'min(bw_mbps,window_kb*8/rtt_ms,mss*8/(rtt_ms/1000)*1.22/sqrt(loss_pct/100)/1e6)/bw_mbps*100', 'min(bw_mbps,window_kb*8/rtt_ms,mss*8/(rtt_ms/1000)*1.22/sqrt(loss_pct/100)/1e6)/bw_mbps*100', '11.2653'], ['window_needed_kb', 'bw_mbps*rtt_ms/8', 'bw_mbps*rtt_ms/8', '500.0']]], 'db_sizing': ['Database Sizing', 'Table, index, replica and growth storage planning.', [('rows_m', 'Rows millions', 50), ('row_bytes', 'Row bytes', 220), ('idx', 'Indexes', 3), ('idx_bytes', 'Index entry bytes', 24), ('repl', 'Replicas', 2), ('growth_pct', 'Monthly growth pct', 5), ('months', 'Months', 12)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['table_gb', 'rows_m*1e6*row_bytes/1e9', 'rows_m*1e6*row_bytes/1e9', '11.0'], ['index_gb', 'rows_m*1e6*idx*idx_bytes/1e9', 'rows_m*1e6*idx*idx_bytes/1e9', '3.6'], ['total_with_replicas_gb', '(rows_m*1e6*row_bytes+rows_m*1e6*idx*idx_bytes)*(1+repl)/1e9', '(rows_m*1e6*row_bytes+rows_m*1e6*idx*idx_bytes)*(1+repl)/1e9', '43.8'], ['future_rows_m', 'rows_m*(1+growth_pct/100)**months', 'rows_m*(1+growth_pct/100)**months', '89.7928'], ['future_total_gb', '(rows_m*1e6*row_bytes+rows_m*1e6*idx*idx_bytes)*(1+growth_pct/100)**months*(1+repl)/1e9', '(rows_m*1e6*row_bytes+rows_m*1e6*idx*idx_bytes)*(1+growth_pct/100)**months*(1+repl)/1e9', '78.6585'], ['shards_at_500gb', 'ceil((rows_m*1e6*row_bytes+rows_m*1e6*idx*idx_bytes)*(1+growth_pct/100)**months*(1+repl)/1e9/500)', 'ceil((rows_m*1e6*row_bytes+rows_m*1e6*idx*idx_bytes)*(1+growth_pct/100)**months*(1+repl)/1e9/500)', '1']]], 'hardy_weinberg': ['Hardy-Weinberg Genetics', 'Allele and genotype frequencies from the recessive frequency.', [('q2', 'Recessive freq', 0.04), ('pop', 'Population', 10000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['q', 'sqrt(q2)', 'sqrt(q2)', '0.2'], ['p', '1-sqrt(q2)', '1-sqrt(q2)', '0.8'], ['carriers_2pq', '2*(1-sqrt(q2))*sqrt(q2)', '2*(1-sqrt(q2))*sqrt(q2)', '0.32'], ['carrier_count', 'pop*2*(1-sqrt(q2))*sqrt(q2)', 'pop*2*(1-sqrt(q2))*sqrt(q2)', '3200.0'], ['homozygous_dominant', '(1-sqrt(q2))**2', '(1-sqrt(q2))**2', '0.64'], ['affected_count', 'pop*q2', 'pop*q2', '400.0']]], 'buffer_ph': ['Buffer pH Designer', 'Henderson-Hasselbalch pH, capacity and shift after adding acid.', [('pka', 'pKa', 4.76), ('a', 'Base conc M', 0.1), ('ha', 'Acid conc M', 0.1), ('vol', 'Volume L', 1)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['ph', 'pka+log10(a/ha)', 'pka+log10(a/ha)', '4.76'], ['ratio', 'a/ha', 'a/ha', '1.0'], ['capacity', '2.303*(a+ha)*a/(a+ha)*ha/(a+ha)', '2.303*(a+ha)*a/(a+ha)*ha/(a+ha)', '0.1152'], ['ph_after_0p01_acid', 'pka+log10((a-0.01)/(ha+0.01))', 'pka+log10((a-0.01)/(ha+0.01))', '4.6728'], ['total_mol', '(a+ha)*vol', '(a+ha)*vol', '0.2'], ['ph_after_0p01_base', 'pka+log10((a+0.01)/(ha-0.01))', 'pka+log10((a+0.01)/(ha-0.01))', '4.8472']]], 'lab_dilution': ['Lab Dilution and Master Mix', 'Stock volume, diluent and master mix with 10 percent overage.', [('stock', 'Stock conc', 10), ('final', 'Final conc', 1), ('vol', 'Final vol uL', 50), ('n', 'Reactions', 8)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['stock_ul', 'final*vol/stock', 'final*vol/stock', '5.0'], ['diluent_ul', 'vol-final*vol/stock', 'vol-final*vol/stock', '45.0'], ['dilution_factor', 'stock/final', 'stock/final', '10.0'], ['master_mix_ul', 'n*vol*1.1', 'n*vol*1.1', '440.0'], ['stock_for_all_ul', 'n*1.1*final*vol/stock', 'n*1.1*final*vol/stock', '44.0'], ['diluent_for_all_ul', 'n*1.1*(vol-final*vol/stock)', 'n*1.1*(vol-final*vol/stock)', '396.0']]], 'weight_dosing': ['Weight-Based Dose Arithmetic', 'Arithmetic only (mg per kg). Always verify with a clinician or pharmacist.', [('weight_kg', 'Weight kg', 20), ('dose_mg_kg', 'Dose mg per kg per day', 15), ('per_day', 'Doses per day', 3), ('conc_mg_ml', 'Concentration mg per ml', 25), ('max_mg_day', 'Max mg per day', 1000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['daily_mg', 'weight_kg*dose_mg_kg', 'weight_kg*dose_mg_kg', '300'], ['per_dose_mg', 'weight_kg*dose_mg_kg/per_day', 'weight_kg*dose_mg_kg/per_day', '100.0'], ['volume_ml_per_dose', 'weight_kg*dose_mg_kg/per_day/conc_mg_ml', 'weight_kg*dose_mg_kg/per_day/conc_mg_ml', '4.0'], ['daily_volume_ml', 'weight_kg*dose_mg_kg/conc_mg_ml', 'weight_kg*dose_mg_kg/conc_mg_ml', '12.0'], ['exceeds_max', "'yes' if weight_kg*dose_mg_kg>max_mg_day else 'no'", "weight_kg*dose_mg_kg>max_mg_day?'yes':'no'", 'no'], ['percent_of_max', 'weight_kg*dose_mg_kg/max_mg_day*100', 'weight_kg*dose_mg_kg/max_mg_day*100', '30.0']]], 'body_metrics': ['Body Metrics', 'Creatinine clearance (Cockcroft-Gault), BSA, BMI and blood pressure figures.', [('age', 'Age', 45), ('weight_kg', 'Weight kg', 70), ('height_cm', 'Height cm', 170), ('creat', 'Creatinine mg/dL', 1), ('female', 'Female 1 or 0', 0), ('sbp', 'Systolic', 120), ('dbp', 'Diastolic', 80)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['crcl_ml_min', '(140-age)*weight_kg/(72*creat)*(0.85 if female else 1)', '(140-age)*weight_kg/(72*creat)*(female?0.85:1)', '92.3611'], ['bsa_m2', 'sqrt(height_cm*weight_kg/3600)', 'sqrt(height_cm*weight_kg/3600)', '1.8181'], ['bmi', 'weight_kg/(height_cm/100)**2', 'weight_kg/(height_cm/100)**2', '24.2215'], ['map_mmhg', '(sbp+2*dbp)/3', '(sbp+2*dbp)/3', '93.3333'], ['pulse_pressure', 'sbp-dbp', 'sbp-dbp', '40'], ['ideal_weight_male_kg', '50+2.3*(height_cm/2.54-60)', '50+2.3*(height_cm/2.54-60)', '65.937']]], 'picking_productivity': ['Warehouse Picking Productivity', 'Pickers needed, cost per line and order from daily volume.', [('lines_day', 'Pick lines per day', 4000), ('lines_hr', 'Lines per picker hour', 60), ('shift_h', 'Shift hours', 8), ('eff', 'Efficiency pct', 85), ('cost_day', 'Cost per picker day', 900), ('orders', 'Orders per day', 1200)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['pickers_needed', 'ceil(lines_day/(lines_hr*shift_h*eff/100))', 'ceil(lines_day/(lines_hr*shift_h*eff/100))', '10'], ['lines_per_order', 'lines_day/orders', 'lines_day/orders', '3.3333'], ['cost_per_line', 'ceil(lines_day/(lines_hr*shift_h*eff/100))*cost_day/lines_day', 'ceil(lines_day/(lines_hr*shift_h*eff/100))*cost_day/lines_day', '2.25'], ['cost_per_order', 'ceil(lines_day/(lines_hr*shift_h*eff/100))*cost_day/orders', 'ceil(lines_day/(lines_hr*shift_h*eff/100))*cost_day/orders', '7.5'], ['capacity_per_picker', 'lines_hr*shift_h*eff/100', 'lines_hr*shift_h*eff/100', '408.0'], ['picker_hours', 'lines_day/lines_hr', 'lines_day/lines_hr', '66.6667']]], 'coldroom_load': ['Cold Room Heat Load', 'Transmission and product load, refrigeration capacity and compressor duty.', [('l', 'Length m', 6), ('w', 'Width m', 4), ('h', 'Height m', 3), ('u', 'U value W/m2K', 0.25), ('t_out', 'Outside C', 35), ('t_in', 'Room C', -18), ('kg_day', 'Product kg per day', 2000), ('cp', 'Specific heat kJ/kgK', 3.2), ('t_prod', 'Product entry C', 5), ('cap_kw', 'Compressor kW', 15)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['surface_m2', '2*(l*w+l*h+w*h)', '2*(l*w+l*h+w*h)', '108'], ['transmission_kw', 'u*2*(l*w+l*h+w*h)*(t_out-t_in)/1000', 'u*2*(l*w+l*h+w*h)*(t_out-t_in)/1000', '1.431'], ['product_kw', 'kg_day*cp*(t_prod-t_in)/86400', 'kg_day*cp*(t_prod-t_in)/86400', '1.7037'], ['total_kw_with_20pct', '1.2*(u*2*(l*w+l*h+w*h)*(t_out-t_in)/1000+kg_day*cp*(t_prod-t_in)/86400)', '1.2*(u*2*(l*w+l*h+w*h)*(t_out-t_in)/1000+kg_day*cp*(t_prod-t_in)/86400)', '3.7616'], ['refrigeration_tr', '1.2*(u*2*(l*w+l*h+w*h)*(t_out-t_in)/1000+kg_day*cp*(t_prod-t_in)/86400)/3.517', '1.2*(u*2*(l*w+l*h+w*h)*(t_out-t_in)/1000+kg_day*cp*(t_prod-t_in)/86400)/3.517', '1.0696'], ['compressor_duty_pct', '1.2*(u*2*(l*w+l*h+w*h)*(t_out-t_in)/1000+kg_day*cp*(t_prod-t_in)/86400)/cap_kw*100', '1.2*(u*2*(l*w+l*h+w*h)*(t_out-t_in)/1000+kg_day*cp*(t_prod-t_in)/86400)/cap_kw*100', '25.0776']]], 'service_level_stock': ['Service Level Safety Stock', 'Safety stock and reorder point with demand and lead-time variability.', [('demand_avg', 'Daily demand avg', 100), ('demand_sd', 'Daily demand sd', 20), ('lead', 'Lead days', 7), ('lead_sd', 'Lead days sd', 1.5), ('z', 'Z', 1.65)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['sigma_lead_demand', 'sqrt(lead*demand_sd**2+demand_avg**2*lead_sd**2)', 'sqrt(lead*demand_sd**2+demand_avg**2*lead_sd**2)', '159.0597'], ['safety_stock', 'z*sqrt(lead*demand_sd**2+demand_avg**2*lead_sd**2)', 'z*sqrt(lead*demand_sd**2+demand_avg**2*lead_sd**2)', '262.4486'], ['lead_demand', 'demand_avg*lead', 'demand_avg*lead', '700'], ['reorder_point', 'demand_avg*lead+z*sqrt(lead*demand_sd**2+demand_avg**2*lead_sd**2)', 'demand_avg*lead+z*sqrt(lead*demand_sd**2+demand_avg**2*lead_sd**2)', '962.4486'], ['cover_days', '(demand_avg*lead+z*sqrt(lead*demand_sd**2+demand_avg**2*lead_sd**2))/demand_avg', '(demand_avg*lead+z*sqrt(lead*demand_sd**2+demand_avg**2*lead_sd**2))/demand_avg', '9.6245'], ['safety_pct_of_lead_demand', 'z*sqrt(lead*demand_sd**2+demand_avg**2*lead_sd**2)/(demand_avg*lead)*100', 'z*sqrt(lead*demand_sd**2+demand_avg**2*lead_sd**2)/(demand_avg*lead)*100', '37.4927']]], 'stock_valuation': ['Stock Valuation FIFO LIFO Average', 'Cost of goods sold under three costing methods from two purchase lots.', [('q1', 'Lot 1 qty', 100), ('c1', 'Lot 1 cost', 50), ('q2', 'Lot 2 qty', 80), ('c2', 'Lot 2 cost', 58), ('sold', 'Units sold', 120), ('price', 'Selling price', 90)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['weighted_avg_cost', '(q1*c1+q2*c2)/(q1+q2)', '(q1*c1+q2*c2)/(q1+q2)', '53.5556'], ['fifo_cogs', 'min(sold,q1)*c1+max(0,sold-q1)*c2', 'min(sold,q1)*c1+max(0,sold-q1)*c2', '6160'], ['lifo_cogs', 'min(sold,q2)*c2+max(0,sold-q2)*c1', 'min(sold,q2)*c2+max(0,sold-q2)*c1', '6640'], ['avg_cogs', 'sold*(q1*c1+q2*c2)/(q1+q2)', 'sold*(q1*c1+q2*c2)/(q1+q2)', '6426.6667'], ['closing_value_fifo', 'q1*c1+q2*c2-(min(sold,q1)*c1+max(0,sold-q1)*c2)', 'q1*c1+q2*c2-(min(sold,q1)*c1+max(0,sold-q1)*c2)', '3480'], ['gross_profit_fifo', 'sold*price-(min(sold,q1)*c1+max(0,sold-q1)*c2)', 'sold*price-(min(sold,q1)*c1+max(0,sold-q1)*c2)', '4640']]], 'bond_pricing': ['Bond Pricing', 'Price, current yield and premium or discount for a coupon bond.', [('face', 'Face value', 1000), ('coupon_pct', 'Coupon pct', 7), ('ytm_pct', 'Yield pct', 8), ('years', 'Years', 10), ('freq', 'Coupons per year', 2)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['price', 'face*coupon_pct/100/freq*(1-(1+ytm_pct/100/freq)**(0-years*freq))/(ytm_pct/100/freq)+face*(1+ytm_pct/100/freq)**(0-years*freq)', 'face*coupon_pct/100/freq*(1-(1+ytm_pct/100/freq)**(0-years*freq))/(ytm_pct/100/freq)+face*(1+ytm_pct/100/freq)**(0-years*freq)', '932.0484'], ['annual_coupon', 'face*coupon_pct/100', 'face*coupon_pct/100', '70.0'], ['current_yield_pct', 'face*coupon_pct/100/(face*coupon_pct/100/freq*(1-(1+ytm_pct/100/freq)**(0-years*freq))/(ytm_pct/100/freq)+face*(1+ytm_pct/100/freq)**(0-years*freq))*100', 'face*coupon_pct/100/(face*coupon_pct/100/freq*(1-(1+ytm_pct/100/freq)**(0-years*freq))/(ytm_pct/100/freq)+face*(1+ytm_pct/100/freq)**(0-years*freq))*100', '7.5103'], ['premium_discount', 'face*coupon_pct/100/freq*(1-(1+ytm_pct/100/freq)**(0-years*freq))/(ytm_pct/100/freq)+face*(1+ytm_pct/100/freq)**(0-years*freq)-face', 'face*coupon_pct/100/freq*(1-(1+ytm_pct/100/freq)**(0-years*freq))/(ytm_pct/100/freq)+face*(1+ytm_pct/100/freq)**(0-years*freq)-face', '-67.9516'], ['total_coupons', 'face*coupon_pct/100*years', 'face*coupon_pct/100*years', '700.0'], ['periods', 'years*freq', 'years*freq', '20']]], 'relativity_lab': ['Special Relativity', 'Lorentz factor, time dilation, length contraction and Doppler shift.', [('v_frac', 'Speed as fraction of c', 0.6), ('t0', 'Proper time s', 10), ('l0', 'Proper length m', 100), ('f0', 'Frequency MHz', 100)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['gamma', '1/sqrt(1-v_frac**2)', '1/sqrt(1-v_frac**2)', '1.25'], ['dilated_time_s', 't0/sqrt(1-v_frac**2)', 't0/sqrt(1-v_frac**2)', '12.5'], ['contracted_length_m', 'l0*sqrt(1-v_frac**2)', 'l0*sqrt(1-v_frac**2)', '80.0'], ['doppler_receding_mhz', 'f0*sqrt((1-v_frac)/(1+v_frac))', 'f0*sqrt((1-v_frac)/(1+v_frac))', '50.0'], ['kinetic_energy_over_mc2', '1/sqrt(1-v_frac**2)-1', '1/sqrt(1-v_frac**2)-1', '0.25'], ['momentum_over_mc', 'v_frac/sqrt(1-v_frac**2)', 'v_frac/sqrt(1-v_frac**2)', '0.75']]], 'oscillator_lab': ['Spring and Pendulum Lab', 'Period, frequency, energy and damping ratio.', [('m', 'Mass kg', 2), ('k', 'Spring N/m', 200), ('l', 'Pendulum length m', 1), ('g', 'Gravity', 9.80665), ('amp', 'Amplitude m', 0.1), ('c', 'Damping Ns/m', 1)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['spring_period_s', '2*pi*sqrt(m/k)', '2*pi*sqrt(m/k)', '0.6283'], ['spring_freq_hz', 'sqrt(k/m)/(2*pi)', 'sqrt(k/m)/(2*pi)', '1.5915'], ['pendulum_period_s', '2*pi*sqrt(l/g)', '2*pi*sqrt(l/g)', '2.0064'], ['max_speed_ms', 'amp*sqrt(k/m)', 'amp*sqrt(k/m)', '1.0'], ['energy_j', '0.5*k*amp**2', '0.5*k*amp**2', '1.0'], ['damping_ratio', 'c/(2*sqrt(k*m))', 'c/(2*sqrt(k*m))', '0.025']]], 'heat_exchanger_lmtd': ['Heat Exchanger LMTD', 'Log-mean temperature difference, area and flow rates.', [('th_in', 'Hot in C', 90), ('th_out', 'Hot out C', 60), ('tc_in', 'Cold in C', 20), ('tc_out', 'Cold out C', 45), ('u', 'U W/m2K', 500), ('q_kw', 'Duty kW', 200)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['dt1', 'th_in-tc_out', 'th_in-tc_out', '45'], ['dt2', 'th_out-tc_in', 'th_out-tc_in', '40'], ['lmtd', '((th_in-tc_out)-(th_out-tc_in))/log((th_in-tc_out)/(th_out-tc_in))', '((th_in-tc_out)-(th_out-tc_in))/log((th_in-tc_out)/(th_out-tc_in))', '42.4509'], ['area_m2', 'q_kw*1000/(u*(((th_in-tc_out)-(th_out-tc_in))/log((th_in-tc_out)/(th_out-tc_in))))', 'q_kw*1000/(u*(((th_in-tc_out)-(th_out-tc_in))/log((th_in-tc_out)/(th_out-tc_in))))', '9.4226'], ['hot_flow_kg_s', 'q_kw/(4.186*(th_in-th_out))', 'q_kw/(4.186*(th_in-th_out))', '1.5926'], ['cold_flow_kg_s', 'q_kw/(4.186*(tc_out-tc_in))', 'q_kw/(4.186*(tc_out-tc_in))', '1.9111']]], 'solar_geometry': ['Solar Geometry', 'Declination, noon elevation, day length and fixed-tilt rule for a site.', [('lat', 'Latitude deg', 22.57), ('doy', 'Day of year', 345)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['declination_deg', '23.45*sin(2*pi*(284+doy)/365)', '23.45*sin(2*pi*(284+doy)/365)', '-23.1205'], ['noon_elevation_deg', '90-lat+23.45*sin(2*pi*(284+doy)/365)', '90-lat+23.45*sin(2*pi*(284+doy)/365)', '44.3095'], ['day_length_h', '24/pi*acos(-tan(lat*pi/180)*tan(23.45*sin(2*pi*(284+doy)/365)*pi/180))', '24/pi*acos(-tan(lat*pi/180)*tan(23.45*sin(2*pi*(284+doy)/365)*pi/180))', '10.6371'], ['tilt_rule_deg', 'lat*0.76+3.1', 'lat*0.76+3.1', '20.2532'], ['air_mass_noon', '1/cos((lat-23.45*sin(2*pi*(284+doy)/365))*pi/180)', '1/cos((lat-23.45*sin(2*pi*(284+doy)/365))*pi/180)', '1.4316'], ['sun_hours_estimate', '24/pi*acos(-tan(lat*pi/180)*tan(23.45*sin(2*pi*(284+doy)/365)*pi/180))*0.4', '24/pi*acos(-tan(lat*pi/180)*tan(23.45*sin(2*pi*(284+doy)/365)*pi/180))*0.4', '4.2548']]], 'project_appraisal': ['Project Appraisal', 'NPV, payback, profitability index and ROI of an even cash-flow project.', [('invest', 'Investment', 100000), ('cf', 'Annual cash flow', 30000), ('years', 'Years', 5), ('rate', 'Discount pct', 10)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['npv', 'cf*(1-(1+rate/100)**(0-years))/(rate/100)-invest', 'cf*(1-(1+rate/100)**(0-years))/(rate/100)-invest', '13723.6031'], ['payback_years', 'invest/cf', 'invest/cf', '3.3333'], ['profitability_index', 'cf*(1-(1+rate/100)**(0-years))/(rate/100)/invest', 'cf*(1-(1+rate/100)**(0-years))/(rate/100)/invest', '1.1372'], ['roi_pct', '(cf*years-invest)/invest*100', '(cf*years-invest)/invest*100', '50.0'], ['annuity_factor', '(1-(1+rate/100)**(0-years))/(rate/100)', '(1-(1+rate/100)**(0-years))/(rate/100)', '3.7908'], ['discounted_inflows', 'cf*(1-(1+rate/100)**(0-years))/(rate/100)', 'cf*(1-(1+rate/100)**(0-years))/(rate/100)', '113723.6031']]], 'order_unit_economics': ['Online Order Unit Economics', 'Net per order after fees, returns and ads, and orders needed for a profit target.', [('price', 'Selling price', 799), ('cogs', 'Product cost', 300), ('ship', 'Shipping', 60), ('fee_pct', 'Platform fee pct', 12), ('return_pct', 'Return pct', 8), ('ad', 'Ad cost per order', 90), ('target', 'Profit target', 100000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['fees', 'price*fee_pct/100', 'price*fee_pct/100', '95.88'], ['net_per_order', 'price*(1-return_pct/100)-cogs-ship-price*fee_pct/100-ad', 'price*(1-return_pct/100)-cogs-ship-price*fee_pct/100-ad', '189.2'], ['net_margin_pct', '(price*(1-return_pct/100)-cogs-ship-price*fee_pct/100-ad)/price*100', '(price*(1-return_pct/100)-cogs-ship-price*fee_pct/100-ad)/price*100', '23.6796'], ['breakeven_roas', 'price/(price*(1-return_pct/100)-cogs-ship-price*fee_pct/100)', 'price/(price*(1-return_pct/100)-cogs-ship-price*fee_pct/100)', '2.8617'], ['orders_for_target', 'ceil(target/(price*(1-return_pct/100)-cogs-ship-price*fee_pct/100-ad))', 'ceil(target/(price*(1-return_pct/100)-cogs-ship-price*fee_pct/100-ad))', '529'], ['revenue_for_target', 'ceil(target/(price*(1-return_pct/100)-cogs-ship-price*fee_pct/100-ad))*price', 'ceil(target/(price*(1-return_pct/100)-cogs-ship-price*fee_pct/100-ad))*price', '422671']]], 'hash_security_bounds': ['Hash and Key Strength', 'Birthday bound, brute-force time and collision probability.', [('bits', 'Hash or key bits', 64), ('guesses', 'Guesses per second', 1000000000000.0), ('n', 'Hashes stored', 1000000000.0)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['birthday_bound_bits', 'bits/2', 'bits/2', '32.0'], ['birthday_ops_log10', 'bits/2*log10(2)', 'bits/2*log10(2)', '9.633'], ['bruteforce_years', '2**(bits-1)/guesses/31557600', '2**(bits-1)/guesses/31557600', '0.2923'], ['collision_probability', '1-exp(-n*(n-1)/2/2**bits)', '1-exp(-n*(n-1)/2/2**bits)', '0.0267'], ['keyspace_log10', 'bits*log10(2)', 'bits*log10(2)', '19.2659'], ['bits_for_1e-9_collision', 'log(n*(n-1)/2/1e-9)/log(2)', 'log(n*(n-1)/2/1e-9)/log(2)', '88.6921']]], 'z_test_ci': ['Z Test and Confidence Interval', 'Z statistic, 95 percent interval and sample size for a target margin.', [('xbar', 'Sample mean', 52), ('mu0', 'Hypothesised mean', 50), ('sd', 'Known sd', 8), ('n', 'Sample size', 64), ('margin', 'Desired margin', 1.5)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['std_error', 'sd/sqrt(n)', 'sd/sqrt(n)', '1.0'], ['z_score', '(xbar-mu0)/(sd/sqrt(n))', '(xbar-mu0)/(sd/sqrt(n))', '2.0'], ['ci_low', 'xbar-1.96*sd/sqrt(n)', 'xbar-1.96*sd/sqrt(n)', '50.04'], ['ci_high', 'xbar+1.96*sd/sqrt(n)', 'xbar+1.96*sd/sqrt(n)', '53.96'], ['significant_95', "'yes' if abs((xbar-mu0)/(sd/sqrt(n)))>1.96 else 'no'", "abs((xbar-mu0)/(sd/sqrt(n)))>1.96?'yes':'no'", 'yes'], ['n_for_margin', 'ceil((1.96*sd/margin)**2)', 'ceil((1.96*sd/margin)**2)', '110']]], 'ab_sample_size': ['A/B Test Sample Size', 'Visitors per variant and test length for a relative lift.', [('base_pct', 'Baseline conversion pct', 5), ('mde_pct', 'Relative lift pct', 10), ('traffic', 'Daily visitors', 2000)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['variant_rate_pct', 'base_pct*(1+mde_pct/100)', 'base_pct*(1+mde_pct/100)', '5.5'], ['abs_lift_pct', 'base_pct*mde_pct/100', 'base_pct*mde_pct/100', '0.5'], ['n_per_variant', 'ceil(2.8**2*(base_pct/100*(1-base_pct/100)+base_pct/100*(1+mde_pct/100)*(1-base_pct/100*(1+mde_pct/100)))/(base_pct/100*mde_pct/100)**2)', 'ceil(2.8**2*(base_pct/100*(1-base_pct/100)+base_pct/100*(1+mde_pct/100)*(1-base_pct/100*(1+mde_pct/100)))/(base_pct/100*mde_pct/100)**2)', '31196'], ['total_visitors', '2*ceil(2.8**2*(base_pct/100*(1-base_pct/100)+base_pct/100*(1+mde_pct/100)*(1-base_pct/100*(1+mde_pct/100)))/(base_pct/100*mde_pct/100)**2)', '2*ceil(2.8**2*(base_pct/100*(1-base_pct/100)+base_pct/100*(1+mde_pct/100)*(1-base_pct/100*(1+mde_pct/100)))/(base_pct/100*mde_pct/100)**2)', '62392'], ['days_needed', 'ceil(2*ceil(2.8**2*(base_pct/100*(1-base_pct/100)+base_pct/100*(1+mde_pct/100)*(1-base_pct/100*(1+mde_pct/100)))/(base_pct/100*mde_pct/100)**2)/traffic)', 'ceil(2*ceil(2.8**2*(base_pct/100*(1-base_pct/100)+base_pct/100*(1+mde_pct/100)*(1-base_pct/100*(1+mde_pct/100)))/(base_pct/100*mde_pct/100)**2)/traffic)', '32'], ['weeks_needed', 'ceil(2*ceil(2.8**2*(base_pct/100*(1-base_pct/100)+base_pct/100*(1+mde_pct/100)*(1-base_pct/100*(1+mde_pct/100)))/(base_pct/100*mde_pct/100)**2)/traffic/7)', 'ceil(2*ceil(2.8**2*(base_pct/100*(1-base_pct/100)+base_pct/100*(1+mde_pct/100)*(1-base_pct/100*(1+mde_pct/100)))/(base_pct/100*mde_pct/100)**2)/traffic/7)', '5']]], 'gst_return': ['GST Output Input Credit', 'Output tax, input credit, net payable and CGST/SGST split.', [('sales', 'Taxable sales', 1000000), ('purchases', 'Taxable purchases', 600000), ('rate', 'GST pct', 18)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['output_tax', 'sales*rate/100', 'sales*rate/100', '180000.0'], ['input_credit', 'purchases*rate/100', 'purchases*rate/100', '108000.0'], ['net_payable', '(sales-purchases)*rate/100', '(sales-purchases)*rate/100', '72000.0'], ['cgst', '(sales-purchases)*rate/200', '(sales-purchases)*rate/200', '36000.0'], ['sgst', '(sales-purchases)*rate/200', '(sales-purchases)*rate/200', '36000.0'], ['effective_rate_pct', '(sales-purchases)*rate/100/sales*100', '(sales-purchases)*rate/100/sales*100', '7.2']]], 'datacenter_power': ['Data Center Power and PUE', 'Facility load, overhead, energy, cost and carbon from IT load and PUE.', [('it_kw', 'IT load kW', 500), ('pue', 'PUE', 1.5), ('tariff', 'Tariff per kWh', 8), ('hours', 'Hours per year', 8760), ('co2', 'kg CO2 per kWh', 0.7)], 'from math import ceil, floor, log, log10, pi, sqrt, sin, cos, tan, atan, acos, exp', 'const {ceil,floor,log,log10,max,min,abs,sqrt,sin,cos,tan,atan,acos,exp}=Math,pi=Math.PI;', [['facility_kw', 'it_kw*pue', 'it_kw*pue', '750.0'], ['overhead_kw', 'it_kw*(pue-1)', 'it_kw*(pue-1)', '250.0'], ['annual_mwh', 'it_kw*pue*hours/1000', 'it_kw*pue*hours/1000', '6570.0'], ['annual_cost', 'it_kw*pue*hours*tariff', 'it_kw*pue*hours*tariff', '52560000.0'], ['co2_tonnes', 'it_kw*pue*hours*co2/1000', 'it_kw*pue*hours*co2/1000', '4599.0'], ['heat_load_tr', 'it_kw/3.517', 'it_kw/3.517', '142.1666']]]}
assert not set(ENG2) & set(ENG), "duplicate calculator key"
ENG.update(ENG2)


def eng_builder(key: str):
    title, desc, inputs, helpers_py, helpers_js, rows = ENG[key]
    args = ", ".join(k for k, _, _ in inputs)
    values = ", ".join(repr(d) for _, _, d in inputs)

    def build(p):
        html = "".join(
            '<label>%s <textarea id="%s">%s</textarea></label>' % (lab, k, d) if isinstance(d, str) else
            '<label>%s <input id="%s" type="number" step="any" value="%s"></label>' % (lab, k, d)
            for k, lab, d in inputs)
        html = ('<div class="row">%s</div><div class="row" id="btns"></div>'
                '<textarea id="out" readonly aria-label="Results"></textarea>'
                '<div id="err" class="err" role="alert"></div>') % html
        read = ",".join("%s=%s$('%s').value" % (k, "" if isinstance(d, str) else "+", k) for k, _, d in inputs)
        js = helpers_js + """
var F={};
function run(only){var out=$('out'),err=$('err');err.textContent='';var %s;
var lines=Object.keys(F).filter(k=>!only||k===only).map(k=>{var x=F[k](%s);
if(typeof x==='number'){if(!isFinite(x)){err.textContent='Check the inputs';x='-';}else x=Math.round(x*1e4)/1e4;}
return k.replace(/_/g,' ')+': '+x;});out.value=lines.join('\\n');}
addBtn('Full report',function(){run();});""" % (read, args)
        feats = [feat(name,
                      py="def %s(%s):\n    x = %s\n    return x if isinstance(x, str) else round(x, 4)" % (name, args, py),
                      test="assert %s(%s) == %s" % (name, values, repr(want) if want[0].isalpha() else want),
                      bench="%s(%s)" % (name, values),
                      js="F['%s']=(%s)=>%s;addBtn('%s',function(){run('%s');});" % (
                          name, args, js_expr, name.replace("_", " "), name))
                 for name, py, js_expr, want in rows]
        return dict(title=title, desc=desc, py="import math\nimport re\n\n" + helpers_py, test="", bench="",
                    html=html, js=js, tail="run();", feats=feats)
    return build


for _key in ENG:
    SPECIES_NAMES += (_key,)
    BUILDERS += (eng_builder(_key),)

# hybrid species: mixes of two or three advanced groups (existing operations, new combinations)
def add_hybrids(limit: int = int(_envf("SWARM_SPECIES_MAX", 6000))) -> None:
    global SPECIES_NAMES, BUILDERS
    groups = parse_adv()
    names, builders = list(SPECIES_NAMES), list(BUILDERS)
    for size in (2, 3):
        combos = list(combinations(groups, size))
        random.Random(size).shuffle(combos)  # deterministic, but not biased toward early groups
        for combo in combos:
            if len(names) >= limit:
                break
            rows = [[(g + "_" + op[0],) + op[1:] for op in groups[g]] for g in combo]
            ops = [r[i] for i in range(max(map(len, rows))) for r in rows if i < len(r)][:12]
            names.append("_x_".join(combo))
            builders.append(adv_builder(names[-1], ops))
    SPECIES_NAMES, BUILDERS = tuple(names), tuple(builders)


add_hybrids()
SPECIES_WEIGHT = 6  # real species are drawn this many times more often than any single hybrid
SPECIES_TABLE = [i for i, _nm in enumerate(SPECIES_NAMES) for _ in range(1 if "_x_" in _nm else SPECIES_WEIGHT)]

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


# --------------------------------------------------------------------------- platform layer (build apps on top)
def adv_defs() -> list:
    out = []
    for g, ops in parse_adv().items():
        for name, py, js, sample, want in ops:
            out.append((g, name, py, js, sample, want))
    return out


def sdk_py_source() -> str:
    rows = ["_T[%r] = lambda s, a, w, L: %s" % (g + "." + name, py) for g, name, py, _j, _s, _w in adv_defs()]
    samples = {g + "." + name: sample for g, name, _p, _j, sample, _w in adv_defs()}
    return ("# Generated by swarm_engine.py - reusable function library (stdlib only).\n" + ADV_PY.strip("\n") +
            "\n\n" + "\n".join(rows) + "\n\nSAMPLES = %r\n\n\n" % samples +
            "def groups():\n    out = {}\n    for k in sorted(_T):\n        g, _, op = k.partition('.')\n        out.setdefault(g, []).append(op)\n    return out\n\n\n"
            "def run(group, op, text):\n    return transform(group + '.' + op, text)\n")


def sdk_js_source() -> str:
    keep = [l for l in ADV_JS.split("\n") if l and not l.startswith(("var T={},inp", "function apply", "addBtn"))]
    body = "\n".join(keep)
    defs = adv_defs()
    ops = "\n".join("T[%s]=(s,a,w,L)=>%s;SAMPLE[%s]=%s;" % (json.dumps(g + "." + n), j, json.dumps(g + "." + n), json.dumps(s))
                    for g, n, _p, j, s, _w in defs)
    return ('/* Generated by swarm_engine.py - SwarmSDK: every tool operation as a plain function. */\n'
            '(function(root){"use strict";\nvar T={},SAMPLE={};\n' + body + "\n" + ops + "\n"
            'var api={groups:function(){var o={};Object.keys(T).sort().forEach(function(k){var i=k.indexOf(".");(o[k.slice(0,i)]=o[k.slice(0,i)]||[]).push(k.slice(i+1));});return o;},\n'
            'run:function(g,op,text){return run1(g+"."+op,String(text));},\n'
            'sample:function(g,op){return SAMPLE[g+"."+op];},\n'
            'registry:function(base){return fetch((base||"")+"registry.json").then(function(r){return r.json();});},\n'
            'search:function(reg,q){q=String(q).toLowerCase();return reg.tools.filter(function(t){return t[1].toLowerCase().indexOf(q)>=0||t[0].indexOf(q)>=0;});},\n'
            'version:2};\nroot.SwarmSDK=api;if(typeof module!=="undefined"&&module.exports)module.exports=api;\n'
            '})(typeof window!=="undefined"?window:globalThis);\n')


def verify_ops() -> tuple:
    """Run every operation in Python and (if node exists) in JavaScript; both must equal the stored answer."""
    defs, bad = adv_defs(), []
    ns: dict = {"__name__": "sdk"}
    exec(compile(sdk_py_source(), "<sdk>", "exec"), ns)
    for g, n, _p, _j, s, w in defs:
        try:
            got = ns["run"](g, n, s)
        except Exception as exc:  # noqa: BLE001
            got = "ERR " + repr(exc)
        if got != w:
            bad.append(("py", g, n, got, w))
    if NODE:
        fd, path = tempfile.mkstemp(suffix=".js")
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(sdk_js_source() + "\nconst D=" + json.dumps([[g, n, s] for g, n, _p, _j, s, _w in defs], ensure_ascii=False) +
                         ";console.log(JSON.stringify(D.map(d=>{try{return SwarmSDK.run(d[0],d[1],d[2]);}catch(e){return 'ERR '+e.message;}})));\n")
            res = subprocess.run([NODE, path], capture_output=True, text=True, timeout=60)
            got_js = json.loads(res.stdout) if res.returncode == 0 else []
            if len(got_js) != len(defs):
                bad.append(("js", "-", "-", res.stderr[:200], "run failed"))
            else:
                bad += [("js", g, n, got, w) for (g, n, _p, _j, _s, w), got in zip(defs, got_js) if got != w]
        finally:
            try:
                os.unlink(path)
            except OSError:
                pass
    return len(defs), bad


ICON = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64"><rect width="64" height="64" rx="14" fill="#0b6e4f"/>'
        '<g fill="#fff"><circle cx="20" cy="22" r="6"/><circle cx="44" cy="22" r="6"/><circle cx="32" cy="44" r="6"/></g>'
        '<path d="M20 22L44 22L32 44Z" fill="none" stroke="#fff" stroke-width="3"/></svg>')
MANIFEST = {"name": "Swarm Tools", "short_name": "Swarm", "start_url": "./index.html", "scope": "./", "display": "standalone",
            "background_color": "#eef1f4", "theme_color": "#0b6e4f",
            "icons": [{"src": "icon.svg", "sizes": "any", "type": "image/svg+xml", "purpose": "any maskable"}]}
SW = """const V='swarm-v2';const SHELL=['./','index.html','app.js','style.css','catalog.js','sdk.js','registry.json'];
self.addEventListener('install',e=>{e.waitUntil(caches.open(V).then(c=>c.addAll(SHELL)).then(()=>self.skipWaiting()));});
self.addEventListener('activate',e=>{e.waitUntil(caches.keys().then(k=>Promise.all(k.filter(x=>x!==V).map(x=>caches.delete(x)))).then(()=>self.clients.claim()));});
self.addEventListener('fetch',e=>{if(e.request.method!=='GET')return;e.respondWith(fetch(e.request).then(r=>{const cp=r.clone();caches.open(V).then(c=>c.put(e.request,cp));return r;}).catch(()=>caches.match(e.request)));});
"""
INDEX = INDEX.replace("</head>", '<link rel="manifest" href="manifest.webmanifest"><meta name="theme-color" content="#0b6e4f">'
                      '<link rel="icon" href="icon.svg" type="image/svg+xml">\n</head>', 1)
INDEX = INDEX.replace("</body>", "<script>if('serviceWorker' in navigator)navigator.serviceWorker.register('sw.js').catch(function(){});</script>\n</body>", 1)


def write_sdk() -> None:
    MODS.mkdir(parents=True, exist_ok=True)
    DOCS.mkdir(parents=True, exist_ok=True)
    write_atomic(DOCS / "sdk.js", sdk_js_source())
    write_atomic(MODS / "swarm_sdk.py", sdk_py_source())


def write_platform(rows: list, champions: dict) -> None:
    groups = {}
    for g, n, *_ in adv_defs():
        groups.setdefault(g, []).append(n)
    reg = {"schema": 2, "generated": int(time.time()), "species": {"total": len(SPECIES_NAMES), "real": sum("_x_" not in n for n in SPECIES_NAMES),
           "slots": len(SPECIES_TABLE)}, "groups": groups, "tools": [[s, n, c] for s, n, c in rows],
           "champions": {k: {"title": v.get("title"), "score": v.get("score"), "features": v.get("features")} for k, v in champions.items()},
           "limits": {"ceiling": CEILING, "disk_soft": DISK_SOFT, "fit_max": FIT_MAX}}
    write_atomic(DOCS / "registry.json", json.dumps(reg, ensure_ascii=False, separators=(",", ":")))
    write_atomic(DOCS / "manifest.webmanifest", json.dumps(MANIFEST))
    write_atomic(DOCS / "sw.js", SW)
    write_atomic(DOCS / "icon.svg", ICON)
    site = os.environ.get("SITE_URL", "").rstrip("/")
    if site:
        urls = "".join("<url><loc>%s/tools/%s.html</loc></url>" % (site, htmllib.escape(s)) for s, _n, _c in rows)
        write_atomic(DOCS / "sitemap.xml", '<?xml version="1.0" encoding="UTF-8"?><urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9"><url><loc>%s/</loc></url>%s</urlset>' % (site, urls))
        write_atomic(DOCS / "robots.txt", "User-agent: *\nAllow: /\nSitemap: %s/sitemap.xml\n" % site)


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
    write_platform(rows, champions)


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
    return {"version": 2, "population": START, "tick": 0, "generation": 0, "champions": {}, "pool": [],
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
    if int(st.get("version", 1)) < 2:  # genome layout changed in v2: keep old champions on disk, restart the gene pool
        st["pool"] = []
        for c in st["champions"].values():
            c["legacy"] = True
        st["version"] = 2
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
        self.disk_cached = 0
        for c in state["champions"].values():
            if not c.get("legacy"):
                self.fit[c["seed"]] = c["score"]
        for seed, score in state["pool"]:
            self.fit[seed] = score
        self.el: list[int] = []
        self.refresh_elites()
        self.agents = array.array("Q")
        while len(self.agents) < state["population"]:
            self.agents.append(self.offspring())

    def refresh_elites(self) -> None:
        self.el = [e[0] for e in self.s["pool"]] or [c["seed"] for c in self.s["champions"].values() if not c.get("legacy")]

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

    def note_disk(self) -> int:
        self.disk_cached = disk_bytes()
        return self.disk_cached

    def grow(self) -> None:
        refresh_limits(len(self.agents) * 8, self.disk_cached)
        pop = self.s["population"]
        if pop < CEILING and not memory_pressure():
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
        if len(fit) > FIT_MAX:  # raised 100x (was 20000/10000): only trims to stop unbounded RAM growth
            keep = {e[0] for e in self.s["pool"]} | {c["seed"] for c in self.s["champions"].values()}
            top = dict(sorted(fit.items(), key=lambda kv: -kv[1])[:FIT_MAX // 2])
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
                st["passed"], st["failed"], st["promoted"], sw.note_disk() / 1048576))
            if sw.s["tick"] % 6 == 0:
                r = resources()
                log("  ram avail=%.0fMB rss=%.0fMB ceiling=%s disk_free=%.0fMB disk_cap=%.0fMB" % (
                    r["ram_avail"] / 1048576, r["rss"] / 1048576, format(CEILING, ","),
                    r["disk_free"] / 1048576, DISK_SOFT / 1048576))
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
    refresh_limits()
    write_sdk()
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


def cli() -> int:
    ap = argparse.ArgumentParser(description="swarm_engine v2")
    ap.add_argument("--doctor", action="store_true", help="show RAM/disk and the limits derived from them")
    ap.add_argument("--list", action="store_true", help="show species / group / operation counts")
    ap.add_argument("--run", nargs=3, metavar=("GROUP", "OP", "TEXT"), help="run one operation")
    ap.add_argument("--verify", action="store_true", help="check every operation in Python and JavaScript")
    ap.add_argument("--once", type=int, metavar="N", help="evaluate N random genomes without touching disk")
    ap.add_argument("--serve", nargs="?", const=8000, type=int, metavar="PORT", help="serve ./docs locally")
    a = ap.parse_args()
    if a.doctor:
        r = refresh_limits()
        mb = lambda v: "%.0f MB" % (v / 1048576)  # noqa: E731
        print("RAM total %s | available %s | this process %s" % (mb(r["ram_total"]), mb(r["ram_avail"]), mb(r["rss"])))
        print("disk free %s | cpus %d | workers %d" % (mb(r["disk_free"]), r["cpus"], WORKERS))
        print("agent ceiling %s (%s) | fit cache %s | disk cap %s | catalog cap %s" % (
            format(CEILING, ","), mb(CEILING * 8), format(FIT_MAX, ","), mb(DISK_SOFT), mb(CATALOG_LIMIT)))
    elif a.list:
        g = parse_adv()
        print("species %d (real %d, hybrid %d) | gene slots %d | groups %d | operations %d | catalog tools %d" % (
            len(SPECIES_NAMES), sum("_x_" not in n for n in SPECIES_NAMES), sum("_x_" in n for n in SPECIES_NAMES),
            len(SPECIES_TABLE), len(g), sum(len(v) for v in g.values()), len(catalog())))
        for k, v in g.items():
            print("  %-16s %s" % (k, " ".join(o[0] for o in v)))
    elif a.run:
        ns: dict = {}
        exec(compile(sdk_py_source(), "<sdk>", "exec"), ns)
        print(ns["run"](*a.run))
    elif a.verify:
        total, bad = verify_ops()
        print("checked %d operations (js=%s): %d problems" % (total, bool(NODE), len(bad)))
        for b in bad:
            print("  ", b)
        return 1 if bad else 0
    elif a.once:
        rng, ok, top = random.Random(), 0, []
        for _ in range(a.once):
            res = evaluate(rng.getrandbits(64))
            ok += res["ok"]
            if res["ok"]:
                top.append((res["score"], res["slot"]))
        print("passed %d/%d" % (ok, a.once))
        for sc, slot in sorted(top, reverse=True)[:5]:
            print("  %.1f %s" % (sc, slot))
    elif a.serve is not None:
        import functools
        import http.server
        handler = functools.partial(http.server.SimpleHTTPRequestHandler, directory=str(DOCS))
        print("serving %s on http://localhost:%d" % (DOCS, a.serve))
        http.server.ThreadingHTTPServer(("", a.serve), handler).serve_forever()
    else:
        asyncio.run(amain())
    return 0


if __name__ == "__main__":
    sys.exit(cli())
