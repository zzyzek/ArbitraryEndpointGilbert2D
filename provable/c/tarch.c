// SPDX-License-Identifier: CC0-1.0
//
// tarch.c
//
// Both-interior (T) jobs: exact C ports of the Lean step checks of
// tt_rule.js (sep, zoom, U-turn) and two new steps:
//
//   detour  the part left of a cut c (no ends) is a corner job between its
//           two right corners; the rest is a WS job (two paths, both ports
//           on its left side): split by a row between the ends (U-turn), or
//           a corner strip plus a W job (layout O or P) when both ends are on
//           one side of the row.
//   arch    the ends lie in M = [c1,c2) x [0,r) on the bottom side; the left
//           part L, the top part Tp over M and the right part R are corner
//           jobs chained L -> Tp -> R; M is a WS job with ports near its two
//           bottom corners: split by a column between the ends, or a corner
//           part plus a W job when both ends are on one side of the column.
//
// A step with a W child is valid when the child satisfies InvW in some frame
// and every admissible port colouring of the child is produced by a colour
// bit with valid corner jobs (the argument of the Lean zoom).
//
// usage:
//   tarch one U V sx sy tx ty
//   tarch rand SEED COUNT MINS MAXS ASPNUM ASPDEN
//
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int x, y; } P;
typedef struct { int x0, y0, w, h; } B;

static P mk(int x, int y) { P p = { x, y }; return p; }
static B bx(int x0, int y0, int w, int h) { B b = { x0, y0, w, h }; return b; }
static int col(P p) { return (p.x + p.y) & 1; }
static int same(P a, P b) { return ( (a.x == b.x) && (a.y == b.y) ); }
static int iabs(int a) { return ( (a < 0) ? -a : a ); }
static int adjp(P a, P b) { return ( (iabs(a.x - b.x) + iabs(a.y - b.y)) == 1 ); }
static int shapeOK(int w, int h) { return ( (w >= 4) && (h >= 4) && (w <= 3 * h) && (h <= 3 * w) ); }
static int evenB(B b) { return ( ((b.w * b.h) % 2) == 0 ); }
static int inB(B b, P p) { return ( (p.x >= b.x0) && (p.x < b.x0 + b.w) && (p.y >= b.y0) && (p.y < b.y0 + b.h) ); }

static int compat(B b, P a, P c) {
  if ( ((b.w % 2) == 1) && ((b.h % 2) == 1) ) { int m = (b.x0 + b.y0) % 2; return ( (col(a) == m) && (col(c) == m) ); }
  return ( col(a) != col(c) );
}
static int nearK(B b, P p, int k) {
  int cx = ( (k & 1) ? (b.x0 + b.w - 1) : b.x0 ), cy = ( (k & 2) ? (b.y0 + b.h - 1) : b.y0 );
  return ( inB(b, p) && ((iabs(cx - p.x) + iabs(cy - p.y)) <= 1) );
}
static int nearAnyB(B b, P p) { for (int k = 0; k < 4; k++) { if (nearK(b, p, k)) { return 1; } } return 0; }
// InvS: one-interior job from p (near a corner) to e
static int invS(B b, P p, P e) {
  return ( shapeOK(b.w, b.h) && inB(b, e) && !same(e, p) && compat(b, p, e) && nearAnyB(b, p) );
}
// Inv1: corner job between a and c near different corners
static int inv1(B b, P a, P c) {
  if ( !shapeOK(b.w, b.h) || !compat(b, a, c) ) { return 0; }
  for (int ka = 0; ka < 4; ka++) for (int kc = 0; kc < 4; kc++) {
    if ( (ka != kc) && nearK(b, a, ka) && nearK(b, c, kc) ) { return 1; }
  }
  return 0;
}
static P pickC(P a, P b, int k) { return ( (col(a) == k) ? a : b ); }
static int adm(P s, P t, P pa, P pb) {
  if (col(s) == col(t)) { return ( (col(pa) == 1 - col(s)) && (col(pb) == 1 - col(s)) ); }
  return ( col(pa) != col(pb) );
}

// ---- W jobs (canonical frame), InvW ----
static P wB1(int lp, int V) { return ( lp ? mk(0, V - 2) : mk(1, V - 1) ); }
static int trapAt(P c, P s, P t) { return ( adjp(s, c) && adjp(t, c) ); }
static int wTrap(int U, int V, P s, P t) {
  return ( trapAt(mk(0, 0), s, t) || trapAt(mk(U - 1, 0), s, t) || trapAt(mk(0, V - 1), s, t) ||
           trapAt(mk(U - 1, V - 1), s, t) );
}
static int inS4(P p) {
  return ( same(p, mk(1, 0)) || same(p, mk(0, 1)) || same(p, mk(2, 1)) || same(p, mk(1, 2)) );
}
static int wInf(int lp, int U, int V, P s, P t) { return ( !lp && (U == 4) && (V == 4) && inS4(s) && inS4(t) ); }
static int invW(int lp, int U, int V, P s, P t) {
  if ( !shapeOK(U, V) || ((U * V) % 2) ) { return 0; }
  B o = bx(0, 0, U, V);
  if ( !inB(o, s) || !inB(o, t) || same(s, t) ) { return 0; }
  P cs[4] = { mk(U - 1, 0), mk(U - 1, 1), mk(0, V - 1), wB1(lp, V) };
  for (int i = 0; i < 4; i++) { if ( same(cs[i], s) || same(cs[i], t) ) { return 0; } }
  return ( !wTrap(U, V, s, t) && !wInf(lp, U, V, s, t) );
}

// frame of a box: local coordinates, flips kx, ky, swap
static P fmap(B b, int kx, int ky, int sw, P p) {
  int x = p.x - b.x0, y = p.y - b.y0;
  if (kx) { x = b.w - 1 - x; }
  if (ky) { y = b.h - 1 - y; }
  return ( sw ? mk(y, x) : mk(x, y) );
}
static int setEq(P a0, P a1, P b0, P b1) { return ( (same(a0, b0) && same(a1, b1)) || (same(a0, b1) && same(a1, b0)) ); }

// W child on box c with port options o1[2] (one port) and o2[2] (the other):
// some frame and layout put the options on the canonical port cells and InvW holds
static int wChild(B c, P s, P t, const P *o1, const P *o2) {
  for (int kx = 0; kx < 2; kx++) for (int ky = 0; ky < 2; ky++) for (int sw = 0; sw < 2; sw++)
  for (int lp = 0; lp < 2; lp++) for (int role = 0; role < 2; role++) {
    int W = ( sw ? c.h : c.w ), H = ( sw ? c.w : c.h );
    P A0 = mk(W - 1, 0), A1 = mk(W - 1, 1), B0 = mk(0, H - 1), B1 = wB1(lp, H);
    P m10 = fmap(c, kx, ky, sw, o1[0]), m11 = fmap(c, kx, ky, sw, o1[1]);
    P m20 = fmap(c, kx, ky, sw, o2[0]), m21 = fmap(c, kx, ky, sw, o2[1]);
    int ok = ( role ? (setEq(m10, m11, B0, B1) && setEq(m20, m21, A0, A1))
                    : (setEq(m10, m11, A0, A1) && setEq(m20, m21, B0, B1)) );
    if ( ok && invW(lp, W, H, fmap(c, kx, ky, sw, s), fmap(c, kx, ky, sw, t)) ) { return 1; }
  }
  return 0;
}

// produced port pairs per bit: (ok, p1, p2); success iff every admissible
// pair of options is produced by some ok bit
static int coverPairs(P s, P t, const P *o1, const P *o2, const int *okb, const P *p1, const P *p2) {
  for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) {
    if (!adm(s, t, o1[i], o2[j])) { continue; }
    int got = 0;
    for (int a = 0; a < 2; a++) { if ( okb[a] && same(p1[a], o1[i]) && same(p2[a], o2[j]) ) { got = 1; } }
    if (!got) { return 0; }
  }
  return 1;
}

// ---- existing T steps (frame coordinates) ----
static int tSepOK(int U, int V, P s, P t, int c, int j) {
  B L = bx(0, 0, c, V), R = bx(c, 0, U - c, V);
  if ( (s.x < c) && (c <= t.x) ) { return ( invS(L, mk(c - 1, j), s) && invS(R, mk(c, j), t) ); }
  if ( (t.x < c) && (c <= s.x) ) { return ( invS(R, mk(c, j), s) && invS(L, mk(c - 1, j), t) ); }
  return 0;
}
static int tZoomOK(int U, int V, P s, P t, int c, int r, int sp) {
  if ( !((s.x < c) && (s.y < r) && (t.x < c) && (t.y < r)) ) { return 0; }
  if (!invW(0, c, r, s, t)) { return 0; }
  int okb[2]; P pa[2], pb[2];
  for (int a = 0; a < 2; a++) {
    B R1, R2; P j1, g, h1, j2;
    if (!sp) {
      R1 = bx(c, 0, U - c, V); R2 = bx(0, r, c, V - r);
      pa[a] = pickC(mk(c - 1, 0), mk(c - 1, 1), a ? 0 : 1); j1 = mk(c, pa[a].y);
      g = pickC(mk(c, V - 1), mk(c, V - 2), evenB(R1) ? 1 - col(j1) : col(j1)); h1 = mk(c - 1, g.y);
      j2 = pickC(mk(0, r), mk(1, r), evenB(R2) ? 1 - col(h1) : col(h1)); pb[a] = mk(j2.x, r - 1);
    } else {
      R1 = bx(0, r, U, V - r); R2 = bx(c, 0, U - c, r);
      pb[a] = pickC(mk(0, r - 1), mk(1, r - 1), a ? 0 : 1); j1 = mk(pb[a].x, r);
      g = pickC(mk(U - 1, r), mk(U - 2, r), evenB(R1) ? 1 - col(j1) : col(j1)); h1 = mk(g.x, r - 1);
      j2 = pickC(mk(c, 0), mk(c, 1), evenB(R2) ? 1 - col(h1) : col(h1)); pa[a] = mk(c - 1, j2.y);
    }
    okb[a] = ( inv1(R1, j1, g) && inv1(R2, h1, j2) );
  }
  P o1[2] = { mk(c - 1, 0), mk(c - 1, 1) }, o2[2] = { mk(0, r - 1), mk(1, r - 1) };
  return coverPairs(s, t, o1, o2, okb, pa, pb);
}
static int tUturnOK(int U, int V, P s, P t, int c, int r, int a) {
  if ( !((c <= s.x) && (c <= t.x)) ) { return 0; }
  B Rs = bx(0, 0, c, V);
  P m0 = pickC(mk(c, 0), mk(c, 1), a ? 0 : 1), k0 = mk(c - 1, m0.y);
  P k1 = pickC(mk(c - 1, V - 1), mk(c - 1, V - 2), evenB(Rs) ? 1 - col(k0) : col(k0)), m1 = mk(c, k1.y);
  B B0 = bx(c, 0, U - c, r), B1 = bx(c, r, U - c, V - r);
  if (!inv1(Rs, k0, k1)) { return 0; }
  if ( (s.y < r) && (r <= t.y) ) { return ( invS(B0, m0, s) && invS(B1, m1, t) ); }
  if ( (t.y < r) && (r <= s.y) ) { return ( invS(B1, m1, s) && invS(B0, m0, t) ); }
  return 0;
}

// ---- new: detour (left corner job + WS with ports on its left side) ----
// returns step code: 1 hsep, 2 hpeel top, 3 hpeel bottom, 0 none
static int detourOK(int U, int V, P s, P t, int c, int r) {
  if ( !((c <= s.x) && (c <= t.x)) ) { return 0; }
  B L = bx(0, 0, c, V);
  int okL[2]; P m0[2], m1[2];
  for (int a = 0; a < 2; a++) {
    m0[a] = pickC(mk(c, 0), mk(c, 1), a ? 0 : 1);
    P k0 = mk(c - 1, m0[a].y);
    P k1 = pickC(mk(c - 1, V - 1), mk(c - 1, V - 2), evenB(L) ? 1 - col(k0) : col(k0));
    m1[a] = mk(c, k1.y);
    okL[a] = inv1(L, k0, k1);
  }
  // hsep (the U-turn)
  for (int a = 0; a < 2; a++) { if ( okL[a] && tUturnOK(U, V, s, t, c, r, a) ) { return 1; } }
  int lo = ( (s.y < t.y) ? s.y : t.y ), hi = ( (s.y < t.y) ? t.y : s.y );
  if (hi < r) {
    // both ends below r: top strip corner job from m1 to g; W child below with ports m0, q
    B T = bx(c, r, U - c, V - r), Bt = bx(c, 0, U - c, r);
    int okb[2]; P q[2];
    for (int a = 0; a < 2; a++) {
      P g = pickC(mk(U - 1, r), mk(U - 2, r), evenB(T) ? 1 - col(m1[a]) : col(m1[a]));
      q[a] = mk(g.x, r - 1);
      okb[a] = ( okL[a] && inv1(T, m1[a], g) );
    }
    P o1[2] = { mk(c, 0), mk(c, 1) }, o2[2] = { mk(U - 1, r - 1), mk(U - 2, r - 1) };
    if ( wChild(Bt, s, t, o1, o2) && coverPairs(s, t, o1, o2, okb, m0, q) ) { return 2; }
  }
  if (lo >= r) {
    B Bs = bx(c, 0, U - c, r), T = bx(c, r, U - c, V - r);
    int okb[2]; P q[2];
    for (int a = 0; a < 2; a++) {
      P g = pickC(mk(U - 1, r - 1), mk(U - 2, r - 1), evenB(Bs) ? 1 - col(m0[a]) : col(m0[a]));
      q[a] = mk(g.x, r);
      okb[a] = ( okL[a] && inv1(Bs, m0[a], g) );
    }
    P o1[2] = { mk(U - 1, r), mk(U - 2, r) }, o2[2] = { mk(c, V - 1), mk(c, V - 2) };
    if ( wChild(T, s, t, o1, o2) && coverPairs(s, t, o1, o2, okb, q, m1) ) { return 3; }
  }
  return 0;
}

// ---- new: arch (L, Tp, R corner jobs; WS on M with ports near its bottom corners) ----
// returns step code: 1 vsep, 2 vpeel right, 3 vpeel left, 0 none
static int archOK(int U, int V, P s, P t, int c1, int c2, int r, int cg) {
  if ( !((c1 <= s.x) && (s.x < c2) && (s.y < r) && (c1 <= t.x) && (t.x < c2) && (t.y < r)) ) { return 0; }
  if ( (c1 < 4) || (U - c2 < 4) || (V - r < 2) ) { return 0; }
  B L = bx(0, 0, c1, V), Tp = bx(c1, r, c2 - c1, V - r), R = bx(c2, 0, U - c2, V);
  int ok[2]; P pa[2], pb[2];
  for (int a = 0; a < 2; a++) {
    pa[a] = pickC(mk(c1, 0), mk(c1, 1), a ? 0 : 1);
    P k0 = mk(c1 - 1, pa[a].y);
    P k1 = pickC(mk(c1 - 1, V - 1), mk(c1 - 1, V - 2), evenB(L) ? 1 - col(k0) : col(k0));
    P j0 = mk(c1, k1.y);
    P j1 = pickC(mk(c2 - 1, V - 1), mk(c2 - 1, V - 2), evenB(Tp) ? 1 - col(j0) : col(j0));
    P m0 = mk(c2, j1.y);
    P m1 = pickC(mk(c2, 0), mk(c2, 1), evenB(R) ? 1 - col(m0) : col(m0));
    pb[a] = mk(c2 - 1, m1.y);
    ok[a] = ( inv1(L, k0, k1) && inv1(Tp, j0, j1) && inv1(R, m0, m1) );
  }
  if ( !ok[0] && !ok[1] ) { return 0; }
  // vsep at cg
  if ( ((s.x < cg) && (cg <= t.x)) || ((t.x < cg) && (cg <= s.x)) ) {
    P el = ( (s.x < cg) ? s : t ), er = ( (s.x < cg) ? t : s );
    B Lm = bx(c1, 0, cg - c1, r), Rm = bx(cg, 0, c2 - cg, r);
    for (int a = 0; a < 2; a++) { if ( ok[a] && invS(Lm, pa[a], el) && invS(Rm, pb[a], er) ) { return 1; } }
  }
  if ( (s.x < cg) && (t.x < cg) ) {
    B Rr = bx(cg, 0, c2 - cg, r), Lp = bx(c1, 0, cg - c1, r);
    int okb[2]; P q[2];
    for (int a = 0; a < 2; a++) {
      P g = pickC(mk(cg, r - 1), mk(cg, r - 2), evenB(Rr) ? 1 - col(pb[a]) : col(pb[a]));
      q[a] = mk(cg - 1, g.y);
      okb[a] = ( ok[a] && inv1(Rr, pb[a], g) );
    }
    P o1[2] = { mk(c1, 0), mk(c1, 1) }, o2[2] = { mk(cg - 1, r - 1), mk(cg - 1, r - 2) };
    if ( wChild(Lp, s, t, o1, o2) && coverPairs(s, t, o1, o2, okb, pa, q) ) { return 2; }
  }
  if ( (s.x >= cg) && (t.x >= cg) ) {
    B Ll = bx(c1, 0, cg - c1, r), Rp = bx(cg, 0, c2 - cg, r);
    int okb[2]; P q[2];
    for (int a = 0; a < 2; a++) {
      P g = pickC(mk(cg - 1, r - 1), mk(cg - 1, r - 2), evenB(Ll) ? 1 - col(pa[a]) : col(pa[a]));
      q[a] = mk(cg, g.y);
      okb[a] = ( ok[a] && inv1(Ll, pa[a], g) );
    }
    P o1[2] = { mk(cg, r - 1), mk(cg, r - 2) }, o2[2] = { mk(c2 - 1, 0), mk(c2 - 1, 1) };
    if ( wChild(Rp, s, t, o1, o2) && coverPairs(s, t, o1, o2, okb, q, pb) ) { return 3; }
  }
  return 0;
}

// ---- frames of the T box ----
static P tfr(int U, int V, int kx, int ky, int sw, P p) {
  int x = ( kx ? (U - 1 - p.x) : p.x ), y = ( ky ? (V - 1 - p.y) : p.y );
  return ( sw ? mk(y, x) : mk(x, y) );
}

static int sepAny(int U, int V, P s, P t) {
  for (int sw = 0; sw < 2; sw++) {
    int U2 = ( sw ? V : U ), V2 = ( sw ? U : V );
    P s2 = tfr(U, V, 0, 0, sw, s), t2 = tfr(U, V, 0, 0, sw, t);
    for (int c = 4; c + 4 <= U2; c++) {
      int js[4] = { 0, 1, V2 - 1, V2 - 2 };
      for (int q = 0; q < 4; q++) { if (tSepOK(U2, V2, s2, t2, c, js[q])) { return 1; } }
    }
  }
  return 0;
}
static int zoomAny(int U, int V, P s, P t) {
  for (int k = 0; k < 4; k++) {
    P s2 = tfr(U, V, k & 1, k >> 1, 0, s), t2 = tfr(U, V, k & 1, k >> 1, 0, t);
    for (int c = 4; c + 4 <= U; c++) for (int r = 4; r + 4 <= V; r++) for (int sp = 0; sp < 2; sp++) {
      if (tZoomOK(U, V, s2, t2, c, r, sp)) { return 1; }
    }
  }
  return 0;
}
static int uturnAny(int U, int V, P s, P t) {
  for (int k = 0; k < 4; k++) for (int sw = 0; sw < 2; sw++) {
    int U2 = ( sw ? V : U ), V2 = ( sw ? U : V );
    P s2 = tfr(U, V, k & 1, k >> 1, sw, s), t2 = tfr(U, V, k & 1, k >> 1, sw, t);
    for (int c = 4; c + 4 <= U2; c++) for (int r = 4; r + 4 <= V2; r++) for (int a = 0; a < 2; a++) {
      if (tUturnOK(U2, V2, s2, t2, c, r, a)) { return 1; }
    }
  }
  return 0;
}
static int detourAny(int U, int V, P s, P t) {
  for (int k = 0; k < 4; k++) for (int sw = 0; sw < 2; sw++) {
    int U2 = ( sw ? V : U ), V2 = ( sw ? U : V );
    P s2 = tfr(U, V, k & 1, k >> 1, sw, s), t2 = tfr(U, V, k & 1, k >> 1, sw, t);
    for (int c = 4; c + 4 <= U2; c++) for (int r = 2; r + 2 <= V2; r++) {
      int z = detourOK(U2, V2, s2, t2, c, r);
      if (z) { return z; }
    }
  }
  return 0;
}
static int archAny(int U, int V, P s, P t, int *outc) {
  for (int k = 0; k < 4; k++) for (int sw = 0; sw < 2; sw++) {
    int U2 = ( sw ? V : U ), V2 = ( sw ? U : V );
    P s2 = tfr(U, V, k & 1, k >> 1, sw, s), t2 = tfr(U, V, k & 1, k >> 1, sw, t);
    int lx = ( (s2.x < t2.x) ? s2.x : t2.x ), hx = ( (s2.x < t2.x) ? t2.x : s2.x );
    int hy = ( (s2.y < t2.y) ? t2.y : s2.y );
    for (int c1 = 4; c1 <= lx; c1++) for (int c2 = hx + 1; c2 + 4 <= U2; c2++)
    for (int r = hy + 1; r + 2 <= V2; r++) for (int cg = c1 + 1; cg < c2; cg++) {
      int z = archOK(U2, V2, s2, t2, c1, c2, r, cg);
      if (z) { if (outc) { outc[0] = k; outc[1] = sw; outc[2] = c1; outc[3] = c2; outc[4] = r; outc[5] = cg; outc[6] = z; } return z; }
    }
  }
  return 0;
}

static int nearCorner(int U, int V, P p) { return nearAnyB(bx(0, 0, U, V), p); }


// ---- geometry of the first valid step, in the original frame (for figures) ----
static P itfr(int U, int V, int kx, int ky, int sw, P q) {
  int x = ( sw ? q.y : q.x ), y = ( sw ? q.x : q.y );
  return mk(( kx ? (U - 1 - x) : x ), ( ky ? (V - 1 - y) : y ));
}
static void gpc(int U, int V, int kx, int ky, int sw, const char *kind, B b, P a, P e, int first) {
  P c0 = itfr(U, V, kx, ky, sw, mk(b.x0, b.y0)), c1 = itfr(U, V, kx, ky, sw, mk(b.x0 + b.w - 1, b.y0 + b.h - 1));
  int x0 = ( (c0.x < c1.x) ? c0.x : c1.x ), y0 = ( (c0.y < c1.y) ? c0.y : c1.y );
  int w = iabs(c0.x - c1.x) + 1, h = iabs(c0.y - c1.y) + 1;
  P a2 = itfr(U, V, kx, ky, sw, a), e2 = itfr(U, V, kx, ky, sw, e);
  printf("%s{\"kind\":\"%s\",\"box\":[%d,%d,%d,%d],\"a\":[%d,%d],\"b\":[%d,%d]}", ( first ? "" : "," ), kind, x0, y0, w, h, a2.x, a2.y, e2.x, e2.y);
}
static int geo(int U, int V, P s, P t) {
  for (int sw = 0; sw < 2; sw++) {
    int U2 = ( sw ? V : U ), V2 = ( sw ? U : V );
    P s2 = tfr(U, V, 0, 0, sw, s), t2 = tfr(U, V, 0, 0, sw, t);
    for (int d = 0; d <= U2; d++) for (int sg = 0; sg < 2; sg++) {
      int c = ( sg ? (U2 / 2 + d + 1) : (U2 / 2 - d) );
      if ( (c < 4) || (c + 4 > U2) ) { continue; }
      int js[4] = { 0, 1, V2 - 1, V2 - 2 };
      for (int q = 0; q < 4; q++) {
        if (!tSepOK(U2, V2, s2, t2, c, js[q])) { continue; }
        int j = js[q]; B L = bx(0, 0, c, V2), R = bx(c, 0, U2 - c, V2);
        int sl = ( s2.x < c );
        printf("{\"step\":\"sep\",\"pieces\":[");
        if (sl) { gpc(U, V, 0, 0, sw, "S", L, s2, mk(c - 1, j), 1); gpc(U, V, 0, 0, sw, "S", R, mk(c, j), t2, 0); }
        else    { gpc(U, V, 0, 0, sw, "S", R, s2, mk(c, j), 1); gpc(U, V, 0, 0, sw, "S", L, mk(c - 1, j), t2, 0); }
        printf("]}\n"); return 1;
      }
    }
  }
  for (int k = 0; k < 4; k++) {
    int kx = k & 1, ky = k >> 1;
    P s2 = tfr(U, V, kx, ky, 0, s), t2 = tfr(U, V, kx, ky, 0, t);
    for (int c = 4; c + 4 <= U; c++) for (int r = 4; r + 4 <= V; r++) for (int sp = 0; sp < 2; sp++) {
      if (!tZoomOK(U, V, s2, t2, c, r, sp)) { continue; }
      for (int a = 0; a < 2; a++) {
        B R1, R2; P j1, g, h1, j2, pa, pb;
        if (!sp) {
          R1 = bx(c, 0, U - c, V); R2 = bx(0, r, c, V - r);
          pa = pickC(mk(c - 1, 0), mk(c - 1, 1), a ? 0 : 1); j1 = mk(c, pa.y);
          g = pickC(mk(c, V - 1), mk(c, V - 2), evenB(R1) ? 1 - col(j1) : col(j1)); h1 = mk(c - 1, g.y);
          j2 = pickC(mk(0, r), mk(1, r), evenB(R2) ? 1 - col(h1) : col(h1)); pb = mk(j2.x, r - 1);
        } else {
          R1 = bx(0, r, U, V - r); R2 = bx(c, 0, U - c, r);
          pb = pickC(mk(0, r - 1), mk(1, r - 1), a ? 0 : 1); j1 = mk(pb.x, r);
          g = pickC(mk(U - 1, r), mk(U - 2, r), evenB(R1) ? 1 - col(j1) : col(j1)); h1 = mk(g.x, r - 1);
          j2 = pickC(mk(c, 0), mk(c, 1), evenB(R2) ? 1 - col(h1) : col(h1)); pa = mk(c - 1, j2.y);
        }
        if ( !(inv1(R1, j1, g) && inv1(R2, h1, j2)) ) { continue; }
        P p1 = pa, p2 = pb;
        if (!adm(s2, t2, p1, p2)) { continue; }
        printf("{\"step\":\"zoom\",\"pieces\":[");
        gpc(U, V, kx, ky, 0, "W", bx(0, 0, c, r), p1, p2, 1);
        gpc(U, V, kx, ky, 0, "C", R1, j1, g, 0);
        gpc(U, V, kx, ky, 0, "C", R2, h1, j2, 0);
        P sw0 = itfr(U, V, kx, ky, 0, s2), tw0 = itfr(U, V, kx, ky, 0, t2);
        printf("],\"wends\":[[%d,%d],[%d,%d]]}\n", sw0.x, sw0.y, tw0.x, tw0.y);
        return 1;
      }
    }
  }
  for (int k = 0; k < 4; k++) for (int sw = 0; sw < 2; sw++) {
    int kx = k & 1, ky = k >> 1, U2 = ( sw ? V : U ), V2 = ( sw ? U : V );
    P s2 = tfr(U, V, kx, ky, sw, s), t2 = tfr(U, V, kx, ky, sw, t);
    for (int c = 4; c + 4 <= U2; c++) for (int r = 4; r + 4 <= V2; r++) for (int a = 0; a < 2; a++) {
      if (!tUturnOK(U2, V2, s2, t2, c, r, a)) { continue; }
      B Rs = bx(0, 0, c, V2);
      P m0 = pickC(mk(c, 0), mk(c, 1), a ? 0 : 1), k0 = mk(c - 1, m0.y);
      P k1 = pickC(mk(c - 1, V2 - 1), mk(c - 1, V2 - 2), evenB(Rs) ? 1 - col(k0) : col(k0)), m1 = mk(c, k1.y);
      B B0 = bx(c, 0, U2 - c, r), B1 = bx(c, r, U2 - c, V2 - r);
      int slo = ( s2.y < r );
      printf("{\"step\":\"uturn\",\"pieces\":[");
      if (slo) { gpc(U, V, kx, ky, sw, "S", B0, s2, m0, 1); gpc(U, V, kx, ky, sw, "C", Rs, k0, k1, 0); gpc(U, V, kx, ky, sw, "S", B1, m1, t2, 0); }
      else     { gpc(U, V, kx, ky, sw, "S", B1, s2, m1, 1); gpc(U, V, kx, ky, sw, "C", Rs, k1, k0, 0); gpc(U, V, kx, ky, sw, "S", B0, m0, t2, 0); }
      printf("]}\n"); return 1;
    }
  }
  printf("{\"step\":\"none\"}\n");
  return 0;
}

static unsigned int st32 = 1;
static double rnd(void) { st32 ^= st32 << 13; st32 ^= st32 >> 17; st32 ^= st32 << 5; return st32 / 4294967296.0; }

int main(int argc, char **argv) {
  if ( (argc >= 8) && !strcmp(argv[1], "one") ) {
    int U = atoi(argv[2]), V = atoi(argv[3]);
    P s = mk(atoi(argv[4]), atoi(argv[5])), t = mk(atoi(argv[6]), atoi(argv[7]));
    int oc[7] = { 0 };
    int ar = archAny(U, V, s, t, oc);
    printf("sep %d zoom %d uturn %d detour %d arch %d", sepAny(U, V, s, t), zoomAny(U, V, s, t),
           uturnAny(U, V, s, t), detourAny(U, V, s, t), ar);
    if (ar) { printf(" [k%d sw%d c1 %d c2 %d r %d cg %d step %d]", oc[0], oc[1], oc[2], oc[3], oc[4], oc[5], oc[6]); }
    printf("\n");
    return 0;
  }
  if ( (argc >= 8) && !strcmp(argv[1], "geo") ) {
    return !geo(atoi(argv[2]), atoi(argv[3]), mk(atoi(argv[4]), atoi(argv[5])), mk(atoi(argv[6]), atoi(argv[7])));
  }
  if ( (argc >= 8) && !strcmp(argv[1], "rand") ) {
    st32 = (unsigned int)atoi(argv[2]) * 2654435761u; if (!st32) { st32 = 1; }
    long CNT = atol(argv[3]); int MINS = atoi(argv[4]), MAXS = atoi(argv[5]);
    int AN = atoi(argv[6]), AD = atoi(argv[7]);
    long tot = 0, base = 0, det = 0, arc = 0, none = 0, nshow = 0;
    while (tot < CNT) {
      int U = MINS + (int)(rnd() * (MAXS - MINS + 1)), V = MINS + (int)(rnd() * (MAXS - MINS + 1));
      if ( (AD * U > AN * V) || (AD * V > AN * U) ) { continue; }
      P s = mk((int)(rnd() * U), (int)(rnd() * V)), t;
      double m = rnd();
      if (m < 0.5) { t = mk(s.x + (int)(rnd() * 9) - 4, s.y + (int)(rnd() * 9) - 4); }
      else if (m < 0.75) { t = mk(s.x + (int)(rnd() * 3) - 1, (int)(rnd() * V)); }
      else if (m < 0.9) { t = mk((int)(rnd() * U), s.y + (int)(rnd() * 3) - 1); }
      else { t = mk((int)(rnd() * U), (int)(rnd() * V)); }
      B o = bx(0, 0, U, V);
      if ( !inB(o, t) || same(s, t) || nearCorner(U, V, s) || nearCorner(U, V, t) || !compat(o, s, t) ) { continue; }
      tot++;
      if ( sepAny(U, V, s, t) || zoomAny(U, V, s, t) || uturnAny(U, V, s, t) ) { base++; continue; }
      if (detourAny(U, V, s, t)) { det++; continue; }
      int oc[7];
      if (archAny(U, V, s, t, oc)) { arc++; continue; }
      none++;
      if (nshow < 10) { nshow++; printf("NONE %d %d %d %d %d %d\n", U, V, s.x, s.y, t.x, t.y); }
    }
    printf("states %ld base %ld detour %ld arch %ld none %ld\n", tot, base, det, arc, none);
    return 0;
  }
  if ( (argc >= 6) && !strcmp(argv[1], "exh") ) {
    int N0 = atoi(argv[2]), N1 = atoi(argv[3]), AN = atoi(argv[4]), AD = atoi(argv[5]);
    int MN = ( (argc >= 8) ? atoi(argv[6]) : 0 ), MD = ( (argc >= 8) ? atoi(argv[7]) : 1 );
    int SMAX = ( (argc >= 9) ? atoi(argv[8]) : N1 );
    long tot = 0, base = 0, det = 0, arc = 0, none = 0, nshow = 0;
    for (int U = N0; U <= N1; U++) for (int V = N0; V <= N1; V++) {
      if ( (AD * U > AN * V) || (AD * V > AN * U) ) { continue; }
      int mx = ( (U > V) ? U : V ), mn = ( (U > V) ? V : U );
      if ( (MD * mx < MN * mn) || (mn > SMAX) ) { continue; }
      B o = bx(0, 0, U, V);
      for (int i = 0; i < U * V; i++) for (int j = i + 1; j < U * V; j++) {
        P s = mk(i % U, i / U), t = mk(j % U, j / U);
        if ( nearCorner(U, V, s) || nearCorner(U, V, t) || !compat(o, s, t) ) { continue; }
        tot++;
        if ( sepAny(U, V, s, t) || zoomAny(U, V, s, t) || uturnAny(U, V, s, t) ) { base++; continue; }
        if (detourAny(U, V, s, t)) { det++; continue; }
        int oc[7];
        if (archAny(U, V, s, t, oc)) { arc++; continue; }
        none++;
        if (getenv("STATS")) {
          // long axis vertical: frame swap if U > V
          int u = U, v = V; P a = s, b = t;
          if (U > V) { u = V; v = U; a = mk(s.y, s.x); b = mk(t.y, t.x); }
          int da = ( (a.x < u - 1 - a.x) ? a.x : u - 1 - a.x ), db = ( (b.x < u - 1 - b.x) ? b.x : u - 1 - b.x );
          int opp = ( ((a.x < u - 1 - a.x) && (b.x > u - 1 - b.x)) || ((a.x > u - 1 - a.x) && (b.x < u - 1 - b.x)) );
          printf("CLS u %d v %d asp %.3f da %d db %d opp %d ya %d yb %d mid %.1f\n", u, v, (double)v / u, da, db, opp, a.y, b.y, (v - 1) / 2.0);
        } else if (nshow < 20) { nshow++; printf("NONE %d %d %d %d %d %d\n", U, V, s.x, s.y, t.x, t.y); }
      }
    }
    printf("exh %d..%d states %ld base %ld detour %ld arch %ld none %ld\n", N0, N1, tot, base, det, arc, none);
    return 0;
  }
  if ( (argc >= 6) && !strcmp(argv[1], "tiers") ) {
    st32 = (unsigned int)atoi(argv[2]) * 2654435761u; if (!st32) { st32 = 1; }
    long CNT = atol(argv[3]); int MINS = atoi(argv[4]), MAXS = atoi(argv[5]);
    long cnt[31][5]; memset(cnt, 0, sizeof(cnt));
    long tot = 0;
    while (tot < CNT) {
      int U = MINS + (int)(rnd() * (MAXS - MINS + 1)), V = MINS + (int)(rnd() * (MAXS - MINS + 1));
      if ( (U > 3 * V) || (V > 3 * U) ) { continue; }
      P s = mk((int)(rnd() * U), (int)(rnd() * V)), t;
      double m = rnd();
      if (m < 0.5) { t = mk(s.x + (int)(rnd() * 9) - 4, s.y + (int)(rnd() * 9) - 4); }
      else if (m < 0.75) { t = mk(s.x + (int)(rnd() * 3) - 1, (int)(rnd() * V)); }
      else if (m < 0.9) { t = mk((int)(rnd() * U), s.y + (int)(rnd() * 3) - 1); }
      else { t = mk((int)(rnd() * U), (int)(rnd() * V)); }
      B o = bx(0, 0, U, V);
      if ( !inB(o, t) || same(s, t) || nearCorner(U, V, s) || nearCorner(U, V, t) || !compat(o, s, t) ) { continue; }
      tot++;
      int mx = ( (U > V) ? U : V ), mn = ( (U > V) ? V : U );
      int bin = (int)(10.0 * mx / mn); if (bin > 30) { bin = 30; }
      int tier;
      if (sepAny(U, V, s, t)) { tier = 0; }
      else if (zoomAny(U, V, s, t)) { tier = 1; }
      else if (uturnAny(U, V, s, t)) { tier = 2; }
      else if (archAny(U, V, s, t, NULL)) { tier = 3; }
      else { tier = 4; }
      cnt[bin][tier]++;
    }
    printf("aspect   sep      zoom     uturn   arch  none\n");
    for (int b = 10; b <= 30; b++) {
      printf("%.1f-%.1f %8ld %8ld %7ld %5ld %5ld\n", b / 10.0, (b + 1) / 10.0, cnt[b][0], cnt[b][1], cnt[b][2], cnt[b][3], cnt[b][4]);
    }
    return 0;
  }
  if ( (argc >= 8) && !strcmp(argv[1], "szfail") ) {
    // exhaustive: shapes with sides in [N0,N1], aspect in [LN/LD, HN/HD]; states where neither sep nor zoom works
    int N0 = atoi(argv[2]), N1 = atoi(argv[3]), LN = atoi(argv[4]), LD = atoi(argv[5]), HN = atoi(argv[6]), HD = atoi(argv[7]);
    double minasp = 99; long tot = 0, fail = 0; int bu = 0, bv = 0; P bs = mk(0,0), bt = mk(0,0);
    for (int U = N0; U <= N1; U++) for (int V = N0; V <= U; V++) {
      if ( (LD * U < LN * V) || (HD * U > HN * V) ) { continue; }
      B o = bx(0, 0, U, V);
      for (int i = 0; i < U * V; i++) for (int j = i + 1; j < U * V; j++) {
        P s = mk(i % U, i / U), t = mk(j % U, j / U);
        if ( nearCorner(U, V, s) || nearCorner(U, V, t) || !compat(o, s, t) ) { continue; }
        tot++;
        if ( sepAny(U, V, s, t) || zoomAny(U, V, s, t) ) { continue; }
        fail++;
        double a = (double)U / V;
        if (a < minasp) { minasp = a; bu = U; bv = V; bs = s; bt = t; }
      }
    }
    printf("states %ld sep+zoom fail %ld min aspect %.4f at %d x %d ends (%d,%d) (%d,%d)\n", tot, fail, minasp, bu, bv, bs.x, bs.y, bt.x, bt.y);
    return 0;
  }
  fprintf(stderr, "usage: tarch one U V sx sy tx ty | tarch rand SEED COUNT MINS MAXS ASPNUM ASPDEN | tarch exh N0 N1 ASPNUM ASPDEN\n");
  return 1;
}
