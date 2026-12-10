"use strict";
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
