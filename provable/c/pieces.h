// SPDX-License-Identifier: CC0-1.0
//
// pieces.h: cells, boxes and the invariants of the proven piece jobs
// (copied from tarch.c): corner (inv1), one-interior (invS), two-path (invW,
// wChild in any frame, adm, coverPairs).
//
#pragma GCC diagnostic ignored "-Wunused-function"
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

