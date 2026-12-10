#!/usr/bin/env python3
"""swarm_engine.py - API-free, scalable, self-evolving software platform (14,044 real tools, Python stdlib only)."""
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
GROWTH = 1.25
START = 250
CEILING = 100_000
RUNTIME = int(os.environ.get("RUNTIME_SECONDS", "18000"))
CHECKPOINT_EVERY = 60
DISK_SOFT = 400 * 1024 * 1024
MASK = (1 << 64) - 1
NODE = shutil.which("node")

FONTS = (
    "system-ui,-apple-system,Segoe UI,Roboto,sans-serif",
    "Georgia,'Times New Roman',serif",
    "ui-monospace,Menlo,Consolas,monospace",
    "Verdana,Geneva,sans-serif",
)
LAYOUTS = (
    "main{border:2px solid var(--fg);border-radius:var(--r);padding:1.4rem}",
    "main{max-width:680px;padding:1.25rem}",
    "main{max-width:860px;box-shadow:0 4px 16px rgba(0,0,0,.12);padding:1.6rem;border-radius:var(--r)}",
    "main{border-top:5px solid var(--ac);padding:1.4rem}",
)


def log(msg: str) -> None:
    print(time.strftime("%H:%M:%S ") + msg, flush=True)


# --------------------------------------------------------------------------- genetics & styling
def bits(seed: int, lo: int, n: int) -> int:
    return (seed >> lo) & ((1 << n) - 1)


def mutate(seed: int, r: random.Random) -> int:
    for _ in range(r.randint(1, 3)):
        seed ^= 1 << r.randrange(64)
    return seed & MASK


def cross(a: int, b: int, r: random.Random) -> int:
    m = r.getrandbits(64)
    return ((a & m) | (b & ~m & MASK)) & MASK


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


def decode(seed: int, n_catalog: int) -> dict:
    return dict(
        seed=seed,
        ci=bits(seed, 0, 16) % n_catalog,
        dec=(2, 3, 4, 5, 6, 8, 4, 6)[bits(seed, 16, 3)],
        radius=(4, 6, 8, 10, 12, 6, 8, 14)[bits(seed, 19, 3)],
        hue=bits(seed, 22, 8) / 256.0,
        bgl=(0.96, 0.98, 0.94, 0.08, 0.11, 0.14, 0.97, 0.06)[bits(seed, 30, 3)],
        fgl=(0.10, 0.12, 0.08, 0.92, 0.95, 0.90, 0.14, 0.96)[bits(seed, 30, 3)],
        sat=(bits(seed, 33, 3) + 2) / 10.0,
        hue2=bits(seed, 36, 8) / 256.0,
        font=bits(seed, 44, 2),
        layout=bits(seed, 46, 2),
        indent=(2, 4)[bits(seed, 48, 1)],
    )


def palette(p: dict):
    bg = hsl_hex(p["hue"], p["sat"] * 0.25, p["bgl"])
    fg = hsl_hex(p["hue"], p["sat"] * 0.2, p["fgl"])
    ac = hsl_hex(p["hue2"], max(0.55, p["sat"]), 0.48)
    on = "#000000" if wcag(ac, "#000000") >= wcag(ac, "#ffffff") else "#ffffff"
    return bg, fg, ac, on


PRELUDE = r"""function $(i){return document.getElementById(i);}
function addBtn(label,fn){var b=document.createElement('button');b.type='button';b.textContent=label;b.onclick=fn;$('btns').appendChild(b);}
"""

CSS = r"""
:root{--bg:@@bg@@;--fg:@@fg@@;--ac:@@ac@@;--on:@@on@@;--r:@@r@@px}
*{box-sizing:border-box}
body{margin:0;padding:1.25rem;background:var(--bg);color:var(--fg);font:16px/1.55 @@font@@}
main{max-width:760px;margin:0 auto}
h1{font-size:1.55rem;margin:.2rem 0}
.tag{display:inline-block;font-size:.78rem;padding:.15rem .55rem;border-radius:99px;background:var(--ac);color:var(--on);margin-bottom:.4rem}
.d{margin:.2rem 0 1rem;opacity:.88}
label{display:block;margin:.55rem 0 .2rem;font-weight:600}
input,select,textarea{font:inherit;color:var(--fg);background:var(--bg);border:2px solid var(--fg);border-radius:var(--r);padding:.5rem .7rem;margin:.2rem .25rem .2rem 0;max-width:100%}
textarea{width:100%;min-height:7.5rem;font-family:ui-monospace,Menlo,Consolas,monospace}
button{font:inherit;font-weight:600;color:var(--on);background:var(--ac);border:2px solid var(--ac);border-radius:var(--r);padding:.5rem 1rem;margin:.25rem .25rem .25rem 0;cursor:pointer}
a{color:var(--fg)}
.row{display:flex;flex-wrap:wrap;align-items:center;gap:.4rem}
.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(170px,1fr));gap:.75rem;margin:.75rem 0}
.box{border:1px solid var(--fg);border-radius:var(--r);padding:.75rem}
.big{font-size:1.3rem;font-weight:700;margin:.6rem 0}
.err{font-weight:700;min-height:1.2em;color:var(--ac)}
table{width:100%;border-collapse:collapse;margin-top:.8rem}
td,th{border:1px solid var(--fg);padding:.4rem .6rem;text-align:left}
"""


def shell(p: dict, cat: str, title: str, desc: str, body: str, js: str) -> str:
    bg, fg, ac, on = palette(p)
    css = F(CSS, bg=bg, fg=fg, ac=ac, on=on, r=p["radius"], font=FONTS[p["font"]]) + LAYOUTS[p["layout"]]
    t = htmllib.escape(title)
    return (
        "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n"
        "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">\n"
        "<meta name=\"description\" content=\"" + htmllib.escape(desc) + "\">\n"
        "<title>" + t + "</title>\n<style>" + css + "</style>\n</head>\n<body>\n<main>\n"
        "<span class=\"tag\">" + htmllib.escape(cat) + "</span>\n"
        "<h1>" + t + "</h1>\n<p class=\"d\">" + htmllib.escape(desc) + "</p>\n" + body +
        "\n<p><a href=\"../index.html\">&#8592; All tools</a></p>\n</main>\n<script>\n(function(){\n"
        + PRELUDE + js + "\n})();\n</script>\n</body>\n</html>\n"
    )


# --------------------------------------------------------------------------- 1. 28 Engineering & Scientific Unit Domains
UNIT_GROUPS = {
    "length": {
        "m": ("Meter", 1.0), "km": ("Kilometer", 1000.0), "cm": ("Centimeter", 0.01), "mm": ("Millimeter", 0.001),
        "um": ("Micrometer", 1e-6), "nm": ("Nanometer", 1e-9), "mi": ("Mile", 1609.344), "yd": ("Yard", 0.9144),
        "ft": ("Foot", 0.3048), "in": ("Inch", 0.0254), "nmi": ("Nautical Mile", 1852.0), "mil": ("Thou/Mil", 2.54e-5),
        "au": ("Astronomical Unit", 1.495978707e11), "ly": ("Light Year", 9.46073047258e15),
    },
    "mass": {
        "kg": ("Kilogram", 1.0), "g": ("Gram", 0.001), "mg": ("Milligram", 1e-6), "ug": ("Microgram", 1e-9),
        "t": ("Metric Ton", 1000.0), "ton_us": ("US Short Ton", 907.18474), "ton_uk": ("UK Long Ton", 1016.0469088),
        "lb": ("Pound", 0.45359237), "oz": ("Ounce", 0.028349523125), "st": ("Stone", 6.35029318),
        "ct": ("Carat", 0.0002), "gr": ("Grain", 6.479891e-5),
    },
    "volume": {
        "l": ("Liter", 1.0), "ml": ("Milliliter", 0.001), "cl": ("Centiliter", 0.01), "dl": ("Deciliter", 0.1),
        "m3": ("Cubic Meter", 1000.0), "cm3": ("Cubic Centimeter", 0.001), "mm3": ("Cubic Millimeter", 1e-6),
        "gal_us": ("US Gallon", 3.785411784), "qt_us": ("US Quart", 0.946352946), "pt_us": ("US Pint", 0.473176473),
        "cup_us": ("US Cup", 0.2365882365), "floz_us": ("US Fluid Ounce", 0.0295735295625),
        "tbsp": ("Tablespoon", 0.01478676478), "tsp": ("Teaspoon", 0.00492892159),
    },
    "area": {
        "m2": ("Square Meter", 1.0), "km2": ("Square Kilometer", 1e6), "cm2": ("Square Centimeter", 1e-4),
        "mm2": ("Square Millimeter", 1e-6), "ha": ("Hectare", 1e4), "acre": ("Acre", 4046.8564224),
        "ft2": ("Square Foot", 0.09290304), "yd2": ("Square Yard", 0.83612736), "in2": ("Square Inch", 0.00064516),
        "mi2": ("Square Mile", 2589988.110336), "sq_rod": ("Square Rod", 25.29285264),
    },
    "speed": {
        "mps": ("Meters/sec", 1.0), "kmh": ("Km/hour", 1 / 3.6), "mph": ("Miles/hour", 0.44704),
        "kn": ("Knot", 1852 / 3600), "fps": ("Feet/sec", 0.3048), "cmps": ("Cm/sec", 0.01),
        "mmps": ("Mm/sec", 0.001), "mach": ("Mach", 343.0), "c_light": ("Speed of Light", 299792458.0),
    },
    "data": {
        "bit": ("Bit", 0.125), "nibble": ("Nibble", 0.5), "byte": ("Byte", 1.0),
        "kb": ("Kilobyte (1000B)", 1e3), "mb": ("Megabyte (1000^2)", 1e6), "gb": ("Gigabyte (1000^3)", 1e9),
        "tb": ("Terabyte (1000^4)", 1e12), "pb": ("Petabyte (1000^5)", 1e15),
        "kib": ("Kibibyte (1024B)", 1024.0), "mib": ("Mebibyte (1024^2)", 1024.0 ** 2),
        "gib": ("Gibibyte (1024^3)", 1024.0 ** 3), "tib": ("Tebibyte (1024^4)", 1024.0 ** 4),
        "kbit": ("Kilobit", 125.0), "mbit": ("Megabit", 125000.0),
    },
    "bandwidth": {
        "bps": ("Bits/sec", 1.0), "kbps": ("Kilobits/sec", 1e3), "mbps": ("Megabits/sec", 1e6),
        "gbps": ("Gigabits/sec", 1e9), "tbps": ("Terabits/sec", 1e12),
        "bytes_s": ("Bytes/sec", 8.0), "kbytes_s": ("Kilobytes/sec", 8e3),
        "mbytes_s": ("Megabytes/sec", 8e6), "gbytes_s": ("Gigabytes/sec", 8e9), "kibps": ("Kibibits/sec", 1024.0),
    },
    "time": {
        "ns": ("Nanosecond", 1e-9), "us": ("Microsecond", 1e-6), "ms": ("Millisecond", 0.001),
        "s": ("Second", 1.0), "min": ("Minute", 60.0), "h": ("Hour", 3600.0),
        "d": ("Day", 86400.0), "wk": ("Week", 604800.0), "fn": ("Fortnight", 1209600.0),
        "mo30": ("Month (30d)", 2592000.0), "yr365": ("Year (365d)", 31536000.0),
    },
    "energy": {
        "j": ("Joule", 1.0), "kj": ("Kilojoule", 1e3), "mj": ("Megajoule", 1e6), "gj": ("Gigajoule", 1e9),
        "cal": ("Calorie", 4.184), "kcal": ("Kilocalorie", 4184.0), "wh": ("Watt-hour", 3600.0),
        "kwh": ("Kilowatt-hour", 3.6e6), "mwh": ("Megawatt-hour", 3.6e9), "btu": ("BTU", 1055.05585),
        "ftlb": ("Foot-pound", 1.35581795), "ev": ("Electronvolt", 1.602176634e-19),
    },
    "pressure": {
        "pa": ("Pascal", 1.0), "kpa": ("Kilopascal", 1e3), "mpa": ("Megapascal", 1e6), "gpa": ("Gigapascal", 1e9),
        "bar": ("Bar", 1e5), "mbar": ("Millibar", 100.0), "psi": ("PSI", 6894.757293),
        "atm": ("Atmosphere", 101325.0), "torr": ("Torr", 133.322368), "mmhg": ("mmHg", 133.322387),
        "inhg": ("inHg", 3386.389),
    },
    "power": {
        "mw_small": ("Milliwatt", 0.001), "w": ("Watt", 1.0), "kw": ("Kilowatt", 1e3), "mw": ("Megawatt", 1e6),
        "gw": ("Gigawatt", 1e9), "hp_mech": ("Mechanical Horsepower", 745.699872),
        "hp_met": ("Metric Horsepower", 735.49875), "btuh": ("BTU/hour", 0.29307107),
        "ton_ref": ("Ton of Refrigeration", 3516.85284),
    },
    "frequency": {
        "mhz_sub": ("Millihertz", 0.001), "hz": ("Hertz", 1.0), "khz": ("Kilohertz", 1e3),
        "mhz": ("Megahertz", 1e6), "ghz": ("Gigahertz", 1e9), "thz": ("Terahertz", 1e12), "rpm": ("RPM", 1 / 60.0),
    },
    "force": {
        "un": ("Micronewton", 1e-6), "mn": ("Millinewton", 0.001), "n": ("Newton", 1.0),
        "kn": ("Kilonewton", 1e3), "mn_big": ("Meganewton", 1e6), "lbf": ("Pound-force", 4.448221615),
        "kgf": ("Kilogram-force", 9.80665), "dyn": ("Dyne", 1e-5),
    },
    "torque": {
        "mnm": ("Millinewton-meter", 0.001), "nm": ("Newton-meter", 1.0), "knm": ("Kilonewton-meter", 1e3),
        "lbft": ("Pound-foot", 1.35581795), "lbin": ("Pound-inch", 0.112984829),
        "ozin": ("Ounce-inch", 0.0070615518), "kgfm": ("Kilogram-force meter", 9.80665),
    },
    "angle": {
        "deg": ("Degree", 1.0), "rad": ("Radian", 180.0 / math.pi), "mrad": ("Milliradian", 0.18 / math.pi),
        "grad": ("Gradian", 0.9), "turn": ("Turn", 360.0), "arcmin": ("Arcminute", 1 / 60.0),
    },
    "density": {
        "kgm3": ("kg/m^3", 1.0), "gcm3": ("g/cm^3", 1000.0), "gl": ("g/L", 1.0),
        "kgl": ("kg/L", 1000.0), "lbft3": ("lb/ft^3", 16.0184634), "lbin3": ("lb/in^3", 27679.9047),
        "lbgal": ("lb/US gal", 119.826427),
    },
    "flow": {
        "m3s": ("m^3/sec", 1.0), "m3h": ("m^3/hour", 1 / 3600.0), "ls": ("Liter/sec", 0.001),
        "lmin": ("Liter/min", 0.001 / 60.0), "lh": ("Liter/hour", 0.001 / 3600.0),
        "gpm": ("US Gallon/min", 6.30901964e-5), "cfm": ("Cubic Feet/min", 0.00047194745),
        "cfs": ("Cubic Feet/sec", 0.0283168466),
    },
    "viscosity": {
        "pas": ("Pascal-second", 1.0), "mpas": ("Millipascal-second", 0.001), "poise": ("Poise", 0.1),
        "cp": ("Centipoise", 0.001), "lbfts": ("lb/(ft*s)", 1.48816394), "reyn": ("Reyn", 6894.75729),
    },
    "illuminance": {
        "lx": ("Lux", 1.0), "klx": ("Kilolux", 1000.0), "fc": ("Foot-candle", 10.7639104),
        "phot": ("Phot", 10000.0), "nox": ("Nox", 0.001),
    },
    "charge": {
        "c": ("Coulomb", 1.0), "mc": ("Millicoulomb", 0.001), "uc": ("Microcoulomb", 1e-6),
        "nc": ("Nanocoulomb", 1e-9), "ah": ("Ampere-hour", 3600.0), "mah": ("Milliampere-hour", 3.6),
        "faraday": ("Faraday", 96485.33212),
    },
    "current": {
        "ua": ("Microampere", 1e-6), "ma": ("Milliampere", 0.001), "a": ("Ampere", 1.0),
        "ka": ("Kiloampere", 1000.0), "aba": ("Abampere", 10.0), "stata": ("Statampere", 3.335641e-10),
    },
    "voltage": {
        "uv": ("Microvolt", 1e-6), "mv": ("Millivolt", 0.001), "v": ("Volt", 1.0),
        "kv": ("Kilovolt", 1000.0), "mv_big": ("Megavolt", 1e6), "abv": ("Abvolt", 1e-8),
    },
    "resistance": {
        "mohm": ("Milliohm", 0.001), "ohm": ("Ohm", 1.0), "kohm": ("Kiloohm", 1000.0),
        "megohm": ("Megaohm", 1e6), "gohm": ("Gigaohm", 1e9), "abohm": ("Abohm", 1e-9),
    },
    "capacitance": {
        "pf": ("Picofarad", 1e-12), "nf": ("Nanofarad", 1e-9), "uf": ("Microfarad", 1e-6),
        "mf": ("Millifarad", 0.001), "f": ("Farad", 1.0), "abf": ("Abfarad", 1e9),
    },
    "inductance": {
        "nh": ("Nanohenry", 1e-9), "uh": ("Microhenry", 1e-6), "mh": ("Millihenry", 0.001),
        "h": ("Henry", 1.0), "kh": ("Kilohenry", 1000.0), "abh": ("Abhenry", 1e-9),
    },
    "magnetic": {
        "t": ("Tesla", 1.0), "mt": ("Millitesla", 0.001), "ut": ("Microtesla", 1e-6),
        "gauss": ("Gauss", 1e-4), "kgauss": ("Kilogauss", 0.1),
    },
    "radioactivity": {
        "bq": ("Becquerel", 1.0), "kbq": ("Kilobecquerel", 1e3), "mbq": ("Megabecquerel", 1e6),
        "ci": ("Curie", 3.7e10), "mci": ("Millicurie", 3.7e7),
    },
    "radiation": {
        "gy": ("Gray", 1.0), "mgy": ("Milligray", 0.001), "rad_d": ("Rad", 0.01),
        "sv": ("Sievert", 1.0), "rem": ("Rem", 0.01),
    },
}

TEMP_UNITS = {"C": "Celsius", "F": "Fahrenheit", "K": "Kelvin", "R": "Rankine"}

TIMEZONES = [
    ("utc_m11", "UTC-11 (Samoa)", -11.0), ("utc_m10", "UTC-10 (Hawaii)", -10.0),
    ("utc_m9", "UTC-9 (Alaska)", -9.0), ("utc_m8", "UTC-8 (PST / Los Angeles)", -8.0),
    ("utc_m7", "UTC-7 (MST / Denver)", -7.0), ("utc_m6", "UTC-6 (CST / Chicago)", -6.0),
    ("utc_m5", "UTC-5 (EST / New York)", -5.0), ("utc_m4", "UTC-4 (AST / Halifax)", -4.0),
    ("utc_m3", "UTC-3 (Sao Paulo / Buenos Aires)", -3.0), ("utc_m2", "UTC-2 (Mid-Atlantic)", -2.0),
    ("utc_m1", "UTC-1 (Azores)", -1.0), ("utc_0", "UTC+0 (GMT / London)", 0.0),
    ("utc_p1", "UTC+1 (CET / Berlin / Paris)", 1.0), ("utc_p2", "UTC+2 (EET / Cairo / Johannesburg)", 2.0),
    ("utc_p3", "UTC+3 (Moscow / Riyadh / Nairobi)", 3.0), ("utc_p3_30", "UTC+3:30 (Tehran)", 3.5),
    ("utc_p4", "UTC+4 (Dubai / Baku)", 4.0), ("utc_p4_30", "UTC+4:30 (Kabul)", 4.5),
    ("utc_p5", "UTC+5 (Karachi / Tashkent)", 5.0), ("utc_p5_30", "UTC+5:30 (IST / India)", 5.5),
    ("utc_p5_45", "UTC+5:45 (Kathmandu)", 5.75), ("utc_p6", "UTC+6 (Dhaka / Almaty)", 6.0),
    ("utc_p6_30", "UTC+6:30 (Yangon / Cocos)", 6.5), ("utc_p7", "UTC+7 (Bangkok / Jakarta)", 7.0),
    ("utc_p8", "UTC+8 (Singapore / Beijing / Perth)", 8.0), ("utc_p9", "UTC+9 (Tokyo / Seoul)", 9.0),
    ("utc_p9_30", "UTC+9:30 (Adelaide)", 9.5), ("utc_p10", "UTC+10 (Sydney / Guam)", 10.0),
    ("utc_p11", "UTC+11 (Solomon Islands)", 11.0), ("utc_p12", "UTC+12 (Auckland / Fiji)", 12.0),
]


# --------------------------------------------------------------------------- Builders
def build_unit_pair(item: dict, p: dict) -> dict:
    src, dst = item["src"], item["dst"]
    sname, factor = item["sname"], item["factor"]
    dec = p["dec"]
    py = (
        f"FACTOR = {factor!r}\nDEC = {dec}\n\n"
        "def convert(v):\n    return v * FACTOR\n\n"
        "def reverse(v):\n    return v / FACTOR\n"
    )
    test = "assert abs(reverse(convert(12.5)) - 12.5) < 1e-6\nassert convert(0) == 0"
    bench = "convert(42.5)"
    body = (
        f'<div class="row"><label>{htmllib.escape(sname)} ({htmllib.escape(src)}) '
        '<input id="v" type="number" step="any" value="1"></label></div>\n'
        '<div class="row" id="btns"></div>\n'
        '<p class="big"><output id="out"></output></p>\n<table id="tbl"></table>'
    )
    js = (
        f"var F={factor!r},REV=false,S={json.dumps(src)},D={json.dumps(dst)},DEC={dec};\n"
        "var inp=$('v'),out=$('out'),tbl=$('tbl');\n"
        "function fmt(x){return Number(x.toPrecision(Math.min(12,DEC+4))).toString();}\n"
        "function run(){\n"
        " var v=parseFloat(inp.value);if(isNaN(v)){out.textContent='';return;}\n"
        " var r=REV?(v/F):(v*F);\n"
        " out.textContent=v+' '+(REV?D:S)+' = '+fmt(r)+' '+(REV?S:D);\n"
        " tbl.textContent='';\n"
        " [1,5,10,25,50,100,500,1000].forEach(function(n){\n"
        "  var tr=document.createElement('tr'),a=document.createElement('td'),b=document.createElement('td');\n"
        "  a.textContent=n+' '+(REV?D:S);b.textContent=fmt(REV?(n/F):(n*F))+' '+(REV?S:D);\n"
        "  tr.appendChild(a);tr.appendChild(b);tbl.appendChild(tr);\n"
        " });\n"
        "}\n"
        "addBtn('Swap Direction',function(){REV=!REV;run();});\n"
        "inp.oninput=run;run();"
    )
    return dict(py=py, test=test, bench=bench, body=body, js=js, nfeat=3)


def build_temp_pair(item: dict, p: dict) -> dict:
    src, dst, sname = item["src"], item["dst"], item["sname"]
    dec = p["dec"]
    py = (
        f"SRC, DST, DEC = {src!r}, {dst!r}, {dec}\n\n"
        "def to_k(v, u):\n"
        "    if u == 'C': return v + 273.15\n"
        "    if u == 'F': return (v - 32) * 5 / 9 + 273.15\n"
        "    if u == 'R': return v * 5 / 9\n"
        "    return v\n\n"
        "def from_k(k, u):\n"
        "    if u == 'C': return k - 273.15\n"
        "    if u == 'F': return (k - 273.15) * 9 / 5 + 32\n"
        "    if u == 'R': return k * 9 / 5\n"
        "    return k\n\n"
        "def convert(v):\n    return round(from_k(to_k(v, SRC), DST), DEC)\n"
    )
    test = "assert abs(from_k(to_k(25.0, SRC), SRC) - 25.0) < 1e-6\nassert isinstance(convert(100), float)"
    bench = "convert(37.0)"
    body = (
        f'<div class="row"><label>{sname} ({src}) <input id="v" type="number" step="any" value="25"></label></div>\n'
        '<div class="row" id="btns"></div>\n<p class="big"><output id="out"></output></p>'
    )
    js = (
        f"var S={json.dumps(src)},D={json.dumps(dst)},DEC={dec};\n"
        "function toK(v,u){return u==='C'?v+273.15:(u==='F'?(v-32)*5/9+273.15:(u==='R'?v*5/9:v));}\n"
        "function frK(k,u){return u==='C'?k-273.15:(u==='F'?(k-273.15)*9/5+32:(u==='R'?k*9/5:k));}\n"
        "function run(){var v=parseFloat($('v').value);$('out').textContent=isNaN(v)?'':v+' '+S+' = '+(+frK(toK(v,S),D).toFixed(DEC))+' '+D;}\n"
        "addBtn('Swap',function(){var t=S;S=D;D=t;run();});\n"
        "$('v').oninput=run;run();"
    )
    return dict(py=py, test=test, bench=bench, body=body, js=js, nfeat=3)


def build_base_pair(item: dict, p: dict) -> dict:
    b1, b2 = item["b1"], item["b2"]
    py = (
        f"B1, B2 = {b1}, {b2}\n"
        "DIGITS = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ'\n\n"
        "def convert(s):\
