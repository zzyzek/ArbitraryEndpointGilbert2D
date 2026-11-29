// SPDX-License-Identifier: CC0-1.0
//
// general_rule.js
//
// Rule checker for arbitrary endpoints (steps 3 and 4 of the Lean plan).
// Fixed rules, no search except one colour bit per U-turn (see W below).
// For every box up to a size bound and every colour-compatible pair of
// ends, runs the rules down to the leaves and reports every place where no
// rule applies or a child breaks its invariant.
//
// Jobs:
//
//   G  {B, a, b}         one path a -> b covering B. Invariant: both sides at
//                        least 4, aspect at most 3, a != b, colour compatible.
//   W  {B, s, t, p, q}   two paths covering B, one from s to a port, one from
//                        the other port to t (the pairing is chosen by the
//                        rule). p, q are ports: cells on B's border whose
//                        partner across the border is already fixed.
//                        Invariant: even area, both sides at least 4, aspect
//                        at most 3.
//
// Rules for G (box with w >= h after transposing):
//
//   leaf    w <= LG: stored path (exists: sides >= 4 and compatible).
//   sepV    the vertical middle cut cv separates a and b: two G jobs, junction
//           in the first row (order 0, 1, h-1, h-2, 2, ...) with the right
//           colour and not on an end.
//   sepH    the horizontal middle cut is allowed and separates a and b: two G
//           jobs, junction in the first column (order w-1, w-2, 0, 1, ...).
//   loop    otherwise (both ends left of cv, after mirroring): U-turn. The
//           strip [0, cw) gets W with ports at its two right corners, the
//           rest gets G between the partners. The port colours are fixed by
//           the rest's colour condition up to one bit; the bit is the first
//           one for which the W job succeeds.
//
// Rules for W:
//
//   leaf    long side <= LW: stored pair of paths (checked with zzn.decide,
//           either pairing).
//   split   a middle cut (halves even, both sides >= 4, aspect <= 3)
//           separates the ports and separates s from t: two G jobs.
//   peel    otherwise a middle cut separates the ports and has s, t on one
//           side N: the other half H gets G from its port to a junction, N
//           gets W with the other port and the junction partner, placed at
//           the corner of N opposite the other port (colour fixed by H).
//
// usage: node general_rule.js MAXSIDE [SAMPLES_PER_SHAPE]
//
"use strict";

var zzn = require("./vendor/zzn.js");

var TR = !!process.env.TRACEJOB;
function tr() { if (TR) { console.log.apply(console, arguments); } }
var LG = Number(process.env.LG || 7),
    LW = Number(process.env.LW || 7);

function col(p) { return ((p[0] + p[1]) & 1); }
function same(p, q) { return ( (p[0] === q[0]) && (p[1] === q[1]) ); }
function inB(B, p) {
  return ( (p[0] >= B.x0) && (p[0] < B.x0 + B.w) && (p[1] >= B.y0) && (p[1] < B.y0 + B.h) );
}
// Aspect at most 7/2.
//
function aspOK(a, b) { return ( (2 * a <= 7 * b) && (2 * b <= 7 * a) ); }
function shapeOK(B) { return ( (B.w >= 4) && (B.h >= 4) && aspOK(B.w, B.h) ); }
function compat(B, a, b) {
  if ( ((B.w * B.h) % 2) === 0 ) { return (col(a) !== col(b)); }
  var m = ((B.x0 + B.y0) & 1);
  return ( (col(a) === m) && (col(b) === m) );
}
function T(p) { return [p[1], p[0]]; }
function TB(B) { return { x0: B.y0, y0: B.x0, w: B.h, h: B.w }; }
function Mx(B, p) { return [2 * B.x0 + B.w - 1 - p[0], p[1]]; }

var wdump = [], uex = [];
var stats = {}, memo = new Map(), fails = new Map(), thinExc = new Set();
function st(k) { stats[k] = (stats[k] || 0) + 1; }
function rel(B, p) { return [p[0] - B.x0, p[1] - B.y0]; }
function keyOf(tag, B, cells) {
  var k = [tag, B.w, B.h, (B.x0 + B.y0) & 1];
  cells.forEach(function (p) { k.push(p[0] - B.x0, p[1] - B.y0); });
  return k.join(",");
}
function fail(kind, info) {
  if (!fails.has(kind)) { fails.set(kind, { n: 0, ex: info, shapes: {}, exs: {} }); }
  var f = fails.get(kind);
  f.n++;
  if (info && info.B) { var sk0 = info.B.w + "x" + info.B.h; if (!f.exs[sk0]) { f.exs[sk0] = info; } }
  if (info && info.B) { var sk = info.B.w + "x" + info.B.h; f.shapes[sk] = (f.shapes[sk] || 0) + 1; }
  return kind;
}

//----------------------------------------------------------------------------
// G
//----------------------------------------------------------------------------

function anchoredG(B, p) {
  var rx = p[0] - B.x0, ry = p[1] - B.y0;
  var onB = ( (rx === 0) || (rx === B.w - 1) || (ry === 0) || (ry === B.h - 1) );
  var dx = Math.min(rx, B.w - 1 - rx), dy = Math.min(ry, B.h - 1 - ry);
  return ( onB && ((dx + dy) <= 3) );
}
function G(B, a, b) {
  if ( !shapeOK(B) || !inB(B, a) || !inB(B, b) || same(a, b) || !compat(B, a, b) ) {
    return fail("G invariant", { B: B, a: a, b: b });
  }
  var lg = Math.max(B.w, B.h), sm = Math.min(B.w, B.h);
  if ( (lg > 3 * sm) && !anchoredG(B, a) && !anchoredG(B, b) ) { st("G aspect>3 unanchored"); if (!PLAN) { fail("G aspect>3 unanchored (seen)", { B: B, a: a, b: b }); } }
  if (B.w < B.h) { return G(TB(B), T(a), T(b)); }
  if ( (B.w <= LG) || ((B.w <= 9) && (B.h <= 7)) ) { st("G leaf"); return null; }
  var k = keyOf("G", B, (a[0] + 64 * a[1] < b[0] + 64 * b[1]) ? [a, b] : [b, a]);
  if (memo.has(k)) { return memo.get(k); }
  memo.set(k, null);
  var r = Grule(B, a, b);
  if ( (r !== null) && (Math.min(B.w, B.h) <= 7) && process.env.THINEXC ) {
    // Thin exception: stored path (finite family, h <= 7).
    st("G thin exception");
    thinExc.add(k);
    r = null;
  }
  memo.set(k, r);
  return r;
}

function cutV(B) {
  var cv = Math.floor(B.w / 2);
  if ( ((B.h % 2) === 1) && ((cv % 2) === 1) ) { cv--; }
  return cv;
}
function cutH(B) {
  var r = Math.floor(B.h / 2);
  if ( ((B.w % 2) === 1) && ((r % 2) === 1) ) { r--; }
  return r;
}
function okH(B, r) {
  return ( (r >= 4) && ((B.h - r) >= 4) && (B.w <= 3 * r) && (B.w <= 3 * (B.h - r)) );
}

function rowOrder(h) {
  var o = [0, 1, h - 1, h - 2];
  for (var y = 2; y < h - 2; y++) { o.push(y); }
  return o;
}

// Cut positions near the middle of a side of length L (other side M), both
// parts at least 4 and aspect at most 3, nearest the middle first.
//
function cutsNear(L, M) {
  var out = [], mid = L / 2, win = Math.max(2, L / 6);
  for (var c = 4; c <= L - 4; c++) {
    if (Math.abs(c - mid) > win) { continue; }
    if ( !aspOK(c, M) || !aspOK(L - c, M) ) { continue; }
    out.push(c);
  }
  out.sort(function (x, y) { return ( (Math.abs(x - mid) - Math.abs(y - mid)) || (x - y) ); });
  return out;
}

// Split at vertical cut c (ax 0) or horizontal cut c (ax 1): the first
// junction (positions near the ends of the cut first) giving compatible
// children. Returns undefined if none.
//
var big = function (B) { return ( Math.min(B.w, B.h) >= 8 ); };
function sepAt(B, a, b, ax, c) {
  var lo = ( (ax === 0) ? { x0: B.x0, y0: B.y0, w: c, h: B.h } : { x0: B.x0, y0: B.y0, w: B.w, h: c } ),
      hi = ( (ax === 0) ? { x0: B.x0 + c, y0: B.y0, w: B.w - c, h: B.h } : { x0: B.x0, y0: B.y0 + c, w: B.w, h: B.h - c } ),
      eL = ( inB(lo, a) ? a : b ), eR = ( inB(lo, a) ? b : a ),
      n = ( (ax === 0) ? B.h : B.w ), order = rowOrder(n);
  for (var i = 0; i < order.length; i++) {
    var k = order[i],
        u = ( (ax === 0) ? [B.x0 + c - 1, B.y0 + k] : [B.x0 + k, B.y0 + c - 1] ),
        v = ( (ax === 0) ? [B.x0 + c, B.y0 + k] : [B.x0 + k, B.y0 + c] );
    if ( same(u, eL) || same(v, eR) || !compat(lo, eL, u) || !compat(hi, v, eR) ) { continue; }
    if (big(B)) { st("sep junction idx " + i + (((c * ((ax === 0) ? B.h : B.w)) % 2 === 1) ? " oddL" : "")); }
    return ( G(lo, eL, u) || G(hi, v, eR) );
  }
  return undefined;
}

function Grule(B, a, b) {
  var i, r, cv = cutsNear(B.w, B.h), ch = cutsNear(B.h, B.w);
  for (i = 0; i < cv.length; i++) {
    if ( ((a[0] - B.x0) < cv[i]) !== ((b[0] - B.x0) < cv[i]) ) {
      r = sepAt(B, a, b, 0, cv[i]);
      if (r !== undefined) { st("G sepV"); if (big(B)) { st("sepV cut rank " + i); } return r; }
    }
  }
  for (i = 0; i < ch.length; i++) {
    if ( ((a[1] - B.y0) < ch[i]) !== ((b[1] - B.y0) < ch[i]) ) {
      r = sepAt(B, a, b, 1, ch[i]);
      if (r !== undefined) { st("G sepH"); return r; }
    }
  }
  // U-turns: vertical strip on the side of both ends, then horizontal band.
  var tried = [];
  var cands = uturns(B, a, b);
  for (i = 0; i < cands.length; i++) {
    var res = tryU(B, a, b, cands[i]);
    if (res === null) { st("G loop " + cands[i].tag); if (big(B)) { st("uturn cand idx " + i + " of " + cands.length); if ( (i > 0) && (uex.length < 30) ) { uex.push(JSON.stringify({ B: B, a: a, b: b, tried: tried, used: cands[i].tag })); } } return null; }
    tried.push(cands[i].tag + ":" + res);
  }
  return fail("G no rule", { B: B, a: a, b: b, tried: tried });
}

// U-turn candidates. A strip at one end of an axis holding both ends: in
// box coordinates mirrored so the strip is at the low end. {ax, flip, cw}.
//
function uturns(B, a, b) {
  var out = [];
  [0, 1].forEach(function (ax) {
    var L = ( (ax === 0) ? B.w : B.h ), M = ( (ax === 0) ? B.h : B.w ),
        pa = ( (ax === 0) ? a[0] - B.x0 : a[1] - B.y0 ), pb = ( (ax === 0) ? b[0] - B.x0 : b[1] - B.y0 );
    [false, true].forEach(function (flip) {
      var qa = ( flip ? (L - 1 - pa) : pa ), qb = ( flip ? (L - 1 - pb) : pb ),
          need = Math.max(qa, qb) + 1,
          cap = ( (M >= 8) ? Math.floor(7 * Math.floor(M / 2) / 2) : 8 ),
          base = Math.min(Math.floor(L / 2), cap);
      var cws = [];
      var nE = need + (need % 2), bE = base - (base % 2), e = Math.max(nE, bE);
      cws.push(e);
      if ( (need > base) && (need !== e) ) { cws.push(need); }
      cws.forEach(function (cw) {
        if ( (cw < 4) || (cw > L - 4) ) { return; }
        var R = L - cw;
        if ( !aspOK(R, M) || !aspOK(cw, M) ) { return; }
        var stripLeaf = wIsLeaf({ w: cw, h: M }),
            okSplit = ( stripLeaf || ((cw <= cap) && (((cw * M) % 2) === 0)) );
        if (!okSplit) { return; }
        out.push({ ax: ax, flip: flip, cw: cw, tag: (ax === 0 ? "V" : "H") + (flip ? "f" : "") + cw });
      });
    });
  });
  // Prefer the long axis, then the narrower strip.
  out.sort(function (x, y) {
    var lx = ( (x.ax === 0) === (B.w >= B.h) ) ? 0 : 1, ly = ( (y.ax === 0) === (B.w >= B.h) ) ? 0 : 1;
    return ( (lx - ly) || (x.cw - y.cw) );
  });
  return out;
}

// Map between box coordinates and the frame of a U-turn candidate:
// frame (i, j) with i along the axis (strip at i < cw), j across.
//
function frameOf(B, U) {
  var L = ( (U.ax === 0) ? B.w : B.h );
  return {
    to: function (i, j) {
      var ii = ( U.flip ? (L - 1 - i) : i );
      return ( (U.ax === 0) ? [B.x0 + ii, B.y0 + j] : [B.x0 + j, B.y0 + ii] );
    },
    M: ( (U.ax === 0) ? B.h : B.w ), L: L
  };
}

function tryU(B, a, b, U) {
  var F = frameOf(B, U), M = F.M, L = F.L, cw = U.cw;
  var lo = F.to(0, 0), hi = F.to(cw - 1, M - 1);
  var strip = { x0: Math.min(lo[0], hi[0]), y0: Math.min(lo[1], hi[1]),
                w: Math.abs(hi[0] - lo[0]) + 1, h: Math.abs(hi[1] - lo[1]) + 1 };
  var r0 = F.to(cw, 0), r1 = F.to(L - 1, M - 1);
  var rest = { x0: Math.min(r0[0], r1[0]), y0: Math.min(r0[1], r1[1]),
               w: Math.abs(r1[0] - r0[0]) + 1, h: Math.abs(r1[1] - r0[1]) + 1 };
  var last = "no ports";
  // Ports u1 near (cw-1, 0), u2 near (cw-1, M-1); partners at i = cw.
  var c1s = [0, 1];
  for (var t1 = 0; t1 < 2; t1++) {
    for (var d1 = 0; d1 < 4; d1++) {
      var u1 = F.to(cw - 1, d1), v1 = F.to(cw, d1);
      if ( (col(u1) !== c1s[t1]) || same(u1, a) || same(u1, b) ) { continue; }
      for (var d2 = 0; d2 < 4; d2++) {
        var u2 = F.to(cw - 1, M - 1 - d2), v2 = F.to(cw, M - 1 - d2);
        if ( same(u2, a) || same(u2, b) || !compat(rest, v1, v2) ) { continue; }
        tr("tryU", U.tag, "bit col", c1s[t1], "u1", u1, "u2", u2);
        var rp = Wplan(strip, a, b, u1, u2);
        if (rp === null) {
          var rw = W(strip, a, b, u1, u2);
          if (rw !== null) { fail("W failed after plan", { B: strip, s: a, t: b, p: u1, q: u2, why: rw }); return rw; }
          return G(rest, v1, v2);
        }
        last = rp;
        break;
      }
      break;
    }
  }
  return last;
}

//----------------------------------------------------------------------------
// W
//----------------------------------------------------------------------------

var wmemo = new Map();

// W returns null on success, else a failure kind (not recorded: the caller
// may try the other colour bit).
//
function W(B, s, t, p, q) {
  tr("W", JSON.stringify(B), "s", s, "t", t, "p", p, "q", q);
  if ( !shapeOK(B) || ( (((B.w * B.h) % 2) !== 0) && !wIsLeaf(B) ) || !inB(B, s) || !inB(B, t) || !inB(B, p) || !inB(B, q) ) {
    fail("W invariant", { B: B, s: s, t: t, p: p, q: q });
    return "W invariant";
  }
  var k = keyOf("W", B, [s, t, p, q]);
  if (wmemo.has(k)) { return wmemo.get(k); }
  var r = Wrule(B, s, t, p, q);
  wmemo.set(k, r);
  return r;
}

function rc(B, p) { return [p[1] - B.y0, p[0] - B.x0]; }

function Wleaf(B, s, t, p, q) {
  var cells = [s, t, p, q];
  for (var i = 0; i < 4; i++) { for (var j = i + 1; j < 4; j++) { if (same(cells[i], cells[j])) { return "W leaf repeated cell"; } } }
  var ok1 = zzn.decide(zzn.Instance(B.h, B.w, rc(B, s), rc(B, p), rc(B, q), rc(B, t))),
      ok2 = ok1 || zzn.decide(zzn.Instance(B.h, B.w, rc(B, s), rc(B, q), rc(B, p), rc(B, t)));
  return ( ok2 ? null : "W leaf unsolvable" );
}

// Candidate cuts of B: {ax: 0 vertical / 1 horizontal, c, lo, hi}, long axis
// first, positions within 2 of the middle (nearest first), halves of even
// area, sides >= 4, aspect <= 3.
//
function cutsW(B) {
  var out = [];
  [ (B.w >= B.h) ? 0 : 1, (B.w >= B.h) ? 1 : 0 ].forEach(function (ax) {
    var L = ( (ax === 0) ? B.w : B.h ), M = ( (ax === 0) ? B.h : B.w );
    cutsNear(L, M).forEach(function (c) {
      if ( ((c * M) % 2) !== 0 ) { return; }
      var lo = ( (ax === 0) ? { x0: B.x0, y0: B.y0, w: c, h: B.h } : { x0: B.x0, y0: B.y0, w: B.w, h: c } ),
          hi = ( (ax === 0) ? { x0: B.x0 + c, y0: B.y0, w: B.w - c, h: B.h } : { x0: B.x0, y0: B.y0 + c, w: B.w, h: B.h - c } );
      out.push({ ax: ax, c: c, lo: lo, hi: hi });
    });
  });
  return out;
}

// A corner cell of N that is not an end and is next to both free ends: no
// two-path cover exists.
//
function trapped(N, s, t, ends) {
  var cs = [[N.x0, N.y0], [N.x0 + N.w - 1, N.y0], [N.x0, N.y0 + N.h - 1], [N.x0 + N.w - 1, N.y0 + N.h - 1]];
  for (var i = 0; i < 4; i++) {
    var c = cs[i];
    var ds = Math.abs(s[0] - c[0]) + Math.abs(s[1] - c[1]), dt = Math.abs(t[0] - c[0]) + Math.abs(t[1] - c[1]);
    if ( (ds === 1) && (dt === 1) ) { return true; }
  }
  return false;
}

// Look-ahead: the W rules with the one-path children assumed solvable.
var PLAN = false;
function Wplan(B, s, t, p, q) {
  var old = PLAN; PLAN = true;
  var r = Wrule(B, s, t, p, q);
  PLAN = old;
  return r;
}
function Gc(B, a, b) { return ( PLAN ? ( (shapeOK(B) && inB(B, a) && inB(B, b) && !same(a, b) && compat(B, a, b)) ? null : "G invariant (plan)" ) : G(B, a, b) ); }
function Wc(B, s, t, p, q) { return ( PLAN ? Wrule(B, s, t, p, q) : W(B, s, t, p, q) ); }
function wIsLeaf(B) { return ( (Math.max(B.w, B.h) <= LW) || ((Math.min(B.w, B.h) <= 7) && (Math.max(B.w, B.h) <= 8)) ); }
var wleaves = {};
function Wrule(B, s, t, p, q) {
  if (wIsLeaf(B)) {
    st("W leaf");
    var sk = Math.max(B.w, B.h) + "x" + Math.min(B.w, B.h);
    wleaves[sk] = (wleaves[sk] || 0) + 1;
    var lr = Wleaf(B, s, t, p, q);
    if ( (lr === null) && process.env.DUMPW ) { wdump.push([B.w, B.h].concat(rel(B, s), rel(B, t), rel(B, p), rel(B, q)).join(",")); }
    return lr;
  }
  var allc = cutsW(B), i, axes = [];
  allc.forEach(function (c) { if (axes.indexOf(c.ax) < 0) { axes.push(c.ax); } });
  for (var ai = 0; ai < axes.length; ai++) {
  var cuts = allc.filter(function (c) { return c.ax === axes[ai]; });
  // split
  for (i = 0; i < cuts.length; i++) {
    var C = cuts[i];
    var sl = inB(C.lo, s), tl = inB(C.lo, t), pl = inB(C.lo, p), ql = inB(C.lo, q);
    if ( (sl !== tl) && (pl !== ql) ) {
      st("W split");
      var Hs = ( sl ? C.lo : C.hi ), Ht = ( sl ? C.hi : C.lo ),
          ps = ( (pl === sl) ? p : q ), pt = ( (pl === sl) ? q : p );
      if ( same(ps, s) || same(pt, t) ) { return "W split port on end"; }
      if ( !compat(Hs, s, ps) || !compat(Ht, pt, t) ) { tr("  split colour", JSON.stringify(Hs), s, ps, JSON.stringify(Ht), pt, t); return "W split colour"; }
      return ( Gc(Hs, s, ps) || Gc(Ht, pt, t) );
    }
  }
  // peel
  for (i = 0; i < cuts.length; i++) {
    var D = cuts[i];
    var sl2 = inB(D.lo, s), tl2 = inB(D.lo, t), pl2 = inB(D.lo, p), ql2 = inB(D.lo, q);
    if ( (sl2 === tl2) && (pl2 !== ql2) ) {
      st("W peel");
      var N = ( sl2 ? D.lo : D.hi ), H = ( sl2 ? D.hi : D.lo ),
          pN = ( (pl2 === sl2) ? p : q ), pH = ( (pl2 === sl2) ? q : p );
      // Junction in N on the cut line, at the end of the cut line away from pN.
      var cands, cx, cy;
      if (D.ax === 0) {
        cx = ( (H.x0 > N.x0) ? (N.x0 + N.w - 1) : N.x0 );
        cy = ( ((pN[1] - N.y0) < N.h / 2) ? (N.y0 + N.h - 1) : N.y0 );
        var dy = ( (cy === N.y0) ? 1 : -1 );
        cands = [[cx, cy], [cx, cy + dy], [cx, cy + 2 * dy], [cx, cy + 3 * dy]];
      } else {
        cy = ( (H.y0 > N.y0) ? (N.y0 + N.h - 1) : N.y0 );
        cx = ( ((pN[0] - N.x0) < N.w / 2) ? (N.x0 + N.w - 1) : N.x0 );
        var dx = ( (cx === N.x0) ? 1 : -1 );
        cands = [[cx, cy], [cx + dx, cy], [cx + 2 * dx, cy], [cx + 3 * dx, cy]];
      }
      for (var j = 0; j < cands.length; j++) {
        var jN = cands[j];
        var jH = ( (D.ax === 0) ? [jN[0] + ((H.x0 > N.x0) ? 1 : -1), jN[1]] : [jN[0], jN[1] + ((H.y0 > N.y0) ? 1 : -1)] );
        if ( (col(jN) === col(pH)) && !same(jN, s) && !same(jN, t) && !same(jN, pN) && !same(jH, pH) &&
             !trapped(N, s, t, [s, t, pN, jN]) ) {
          var rH = Gc(H, pH, jH);
          if (rH !== null) { return rH; }
          return Wc(N, s, t, pN, jN);
        }
      }
      continue;
    }
  }
  }
  return "W no cut";
}

//----------------------------------------------------------------------------

if (TR) {
  var q = process.env.TRACEJOB.split(",").map(Number);
  var r0 = G({ x0: q[2], y0: q[3], w: q[0], h: q[1] }, [q[4], q[5]], [q[6], q[7]]);
  console.log("result", r0);
  process.exit(0);
}
var N = Number(process.argv[2] || 16), S = Number(process.argv[3] || 0), jobs = 0, t0 = Date.now();
var rnd = (function () { var x = 12345; return function (n) { x = (x * 1103515245 + 12345) & 0x7fffffff; return x % n; }; })();
for (var w = 4; w <= N; w++) {
  for (var h = 4; h <= w; h++) {
    if (w > (Number(process.env.TOPA || 3)) * h) { continue; }
    if ( process.env.MINA && (w <= Number(process.env.MINA) * h) ) { continue; }
    if ( process.env.THIN && (h > 7) ) { continue; }
    [0, 1].forEach(function (par) {
      var B = { x0: par, y0: 0, w: w, h: h }, n = w * h;
      if (S > 0) {
        for (var i = 0; i < S; i++) {
          var a = [par + rnd(w), rnd(h)], b = [par + rnd(w), rnd(h)];
          if ( same(a, b) || !compat(B, a, b) ) { continue; }
          jobs++; G(B, a, b);
        }
        return;
      }
      var anch = function (p) {
        var rx = p[0] - B.x0, ry = p[1] - B.y0;
        var onB = ( (rx === 0) || (rx === w - 1) || (ry === 0) || (ry === h - 1) );
        var dx = Math.min(rx, w - 1 - rx), dy = Math.min(ry, h - 1 - ry);
        return ( onB && ((dx + dy) <= 3) );
      };
      for (var i1 = 0; i1 < n; i1++) {
        for (var i2 = i1 + 1; i2 < n; i2++) {
          var a1 = [par + (i1 % w), Math.floor(i1 / w)], b1 = [par + (i2 % w), Math.floor(i2 / w)];
          if (!compat(B, a1, b1)) { continue; }
          if ( process.env.ANCHOR && !(anch(a1) || anch(b1)) ) { continue; }
          jobs++; G(B, a1, b1);
        }
      }
    });
  }
}
if (process.env.DUMPT) { require("fs").writeFileSync(process.env.DUMPT, Array.from(thinExc).map(function (k) { return k.split(",").slice(1).join(","); }).join("\n") + "\n"); }
if (process.env.DUMPW) { require("fs").writeFileSync(process.env.DUMPW, wdump.join("\n") + "\n"); }
var minimal = [];
memo.forEach(function (v, k) {
  if (v === null) { return; }
  var q = k.split(",").map(Number);
  minimal.push({ area: q[1] * q[2], k: k, r: v });
});
minimal.sort(function (x, y) { return x.area - y.area; });
var byShape = {};
minimal.forEach(function (m) { var q = m.k.split(","); var sk = q[1] + "x" + q[2]; if (!byShape[sk]) { byShape[sk] = m.k; } });
var fl = {};
fails.forEach(function (v, k) { fl[k] = { n: v.n, ex: JSON.stringify(v.ex), shapes: JSON.stringify(v.shapes), exs: v.exs }; });
console.log(JSON.stringify({ maxside: N, LG: LG, LW: LW, jobs: jobs, memo: memo.size, wmemo: wmemo.size,
                             stats: stats, uex: uex, thinExc: thinExc.size, wleaves: wleaves, fails: fl, nfailG: minimal.length, smallest: minimal.slice(0, 15).map(function (m) { return m.k; }), firstPerShape: byShape, secs: (Date.now() - t0) / 1000 }, null, 1));
