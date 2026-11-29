// SPDX-License-Identifier: CC0-1.0
//
// tlong.c
//
// Long boxes (aspect above 9/4): does some layout exist whose pieces are
// all proven jobs (corner jobs and one-interior jobs of aspect <= 3,
// two-path jobs in some frame, T jobs with sides >= 20 and aspect <= 9/4),
// or long jobs of the same kinds built recursively?
//
// Long jobs (aspect > 3, long axis vertical after a transpose):
//
//   LC  corner job: ends near two corners.
//       ends on opposite short sides: cut across near the middle, two LC;
//       ends on one short side: cut along near the middle, two LC columns
//       joined at the other short side.
//   LS  one-interior job: p near a corner, x anywhere (p at the bottom
//       after a mirror).
//       top: x in a top part of aspect <= 3: LC from p below, S on top;
//       ring: an LC bottom part (optional), a two-path box M holding the
//       entry and x, an LC strip on one side from the bottom of M to the
//       top, and an LC above M, closing the ring back into M.
//   LT  two-interior job, aspect > 9/4:
//       split: a cut across between the ends, two LS;
//       band: a band through both ends cut into left / middle / right
//       columns; s -> left -> above -> middle -> below -> right -> t
//       (no middle column when the band touches a short side);
//       ring: as for LS with both ends in M.
//
// A step with a two-path piece needs, as in tarch.c, every admissible port
// pair of the piece to be producible with the other pieces valid.
//
// usage:
//   tlong one U V sx sy tx ty
//   tlong rand SEED COUNT MINS MAXS ASPLO ASPHI   (aspects in tenths)
//   tlong exh U V                                  (all end pairs)
//
#include "pieces.h"

static P tp(P p) { return mk(p.y, p.x); }
static B tpB(B b) { return bx(b.y0, b.x0, b.h, b.w); }
static P mxp(B b, P p) { return mk(2 * b.x0 + b.w - 1 - p.x, p.y); }
static P myp(B b, P p) { return mk(p.x, 2 * b.y0 + b.h - 1 - p.y); }
static int corner_of(B b, P p) { for (int k = 0; k < 4; k++) { if (nearK(b, p, k)) { return k; } } return -1; }
static int aspOK94(int w, int h) { return ( (4 * w <= 9 * h) && (4 * h <= 9 * w) ); }

static long nLC, nLS, nLT;
static int TRACE = 0;

// ---- LC ----
static int lcOK(B b, P a, P e) {
  nLC++;
  if ( (b.w < 4) || (b.h < 4) || !inB(b, a) || !inB(b, e) || same(a, e) || !compat(b, a, e) ) { return 0; }
  int ka = corner_of(b, a), ke = corner_of(b, e);
  if ( (ka < 0) || (ke < 0) ) { return 0; }
  int dist = 0;
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { if ( (i != j) && nearK(b, a, i) && nearK(b, e, j) ) { dist = 1; } }
  if (!dist) { return 0; }
  if (shapeOK(b.w, b.h)) { return 1; }
  if (b.w > b.h) { return lcOK(tpB(b), tp(a), tp(e)); }
  int at = ( (ka & 2) != 0 ), et = ( (ke & 2) != 0 );
  if (at != et) {
    if (at) { P q = a; a = e; e = q; }
    for (int d = 0; d <= 2; d++) for (int sg = 0; sg < 2; sg++) {
      int m = ( sg ? (b.h / 2 + d + 1) : (b.h / 2 - d) );
      if ( (m < 4) || (b.h - m < 4) ) { continue; }
      B lo = bx(b.x0, b.y0, b.w, m), hi = bx(b.x0, b.y0 + m, b.w, b.h - m);
      int xs[4] = { b.x0, b.x0 + 1, b.x0 + b.w - 1, b.x0 + b.w - 2 };
      for (int q = 0; q < 4; q++) {
        P j = mk(xs[q], b.y0 + m - 1), j2 = mk(xs[q], b.y0 + m);
        if ( lcOK(lo, a, j) && lcOK(hi, j2, e) ) { return 1; }
      }
    }
    return 0;
  }
  if (at) { return lcOK(b, myp(b, a), myp(b, e)); }
  if (ka & 1) { P q = a; a = e; e = q; }
  for (int d = 0; d <= 2; d++) for (int sg = 0; sg < 2; sg++) {
    int c = ( sg ? (b.w / 2 + d + 1) : (b.w / 2 - d) );
    if ( (c < 4) || (b.w - c < 4) ) { continue; }
    B L = bx(b.x0, b.y0, c, b.h), R = bx(b.x0 + c, b.y0, b.w - c, b.h);
    for (int q = 0; q < 2; q++) {
      P j = mk(b.x0 + c - 1, b.y0 + b.h - 1 - q), j2 = mk(b.x0 + c, b.y0 + b.h - 1 - q);
      if ( lcOK(L, a, j) && lcOK(R, j2, e) ) { return 1; }
    }
  }
  return 0;
}

// ---- ring (shared by LS and LT) ----
// Box b vertical, strip on the right of width ws, M = [x0, x0+w-ws) x [a, bb)
// (relative rows). With a > 0 a bottom part [0, a) is an LC from p0 to the
// entry of M (p0 given, near a bottom corner); with a = 0 the W ends are e1,
// e2 directly. Ports of M: o1 on its right side near its bottom-right corner
// (to the strip), o2 on its top side near its top-left corner (from the part
// above M).
static int ringOK(B b, int ws, int a, int bb, int haveP, P p0, P e1, P e2) {
  int W = b.w - ws;
  if ( (W < 4) || (ws < 4) || (bb - a < 4) || (b.h - bb < 4) || ((a > 0) && (a < 4)) ) { return 0; }
  B M = bx(b.x0, b.y0 + a, W, bb - a), S = bx(b.x0 + W, b.y0 + a, ws, b.h - a), A = bx(b.x0, b.y0 + bb, W, b.h - bb);
  if ( !shapeOK(M.w, M.h) || ((M.w * M.h) % 2) ) { return 0; }
  P o1[2] = { mk(b.x0 + W - 1, b.y0 + a), mk(b.x0 + W - 1, b.y0 + a + 1) };
  P o2[2] = { mk(b.x0, b.y0 + bb - 1), mk(b.x0 + 1, b.y0 + bb - 1) };
  for (int q0 = 0; q0 < ( haveP ? 2 : 1 ); q0++) {
    P s = e1, t = e2;
    if (haveP) {
      B Bt = bx(b.x0, b.y0, b.w, a);
      P x0c = mk(b.x0 + q0, b.y0 + a - 1);
      if (!lcOK(Bt, p0, x0c)) { if (TRACE) { printf("  ring ws %d a %d bb %d: bottom LC %dx%d (%d,%d)->(%d,%d) fails\n", ws, a, bb, Bt.w, Bt.h, p0.x, p0.y, x0c.x, x0c.y); } continue; }
      s = mk(x0c.x, x0c.y + 1);
    }
    if ( !inB(M, s) || !inB(M, t) ) { continue; }
    if (!wChild(M, s, t, o1, o2)) { if (TRACE) { printf("  ring ws %d a %d bb %d: W child fails (s %d,%d t %d,%d)\n", ws, a, bb, s.x, s.y, t.x, t.y); } continue; }
    int ok = 1;
    for (int i = 0; ( ok && (i < 2) ); i++) for (int j = 0; ( ok && (j < 2) ); j++) {
      if (!adm(s, t, o1[i], o2[j])) { continue; }
      int got = 0;
      for (int r = 0; ( !got && (r < 2) ); r++) {
        P r0 = mk(o1[i].x + 1, o1[i].y), r1 = mk(b.x0 + W, b.y0 + b.h - 1 - r);
        P a0 = mk(r1.x - 1, r1.y), a1 = mk(o2[j].x, o2[j].y + 1);
        if ( lcOK(S, r0, r1) && lcOK(A, a0, a1) ) { got = 1; }
      }
      if (!got) { ok = 0; if (TRACE) { printf("  ring ws %d a %d bb %d: port pair %d,%d / %d,%d not produced\n", ws, a, bb, o1[i].x, o1[i].y, o2[j].x, o2[j].y); } }
    }
    if (ok) { return 1; }
  }
  return 0;
}

// Ring searches over strip width and window, both strip sides.
static int ringAny(B b, int haveP, P p0, P e1, P e2) {
  for (int side = 0; side < 2; side++) {
    P q0 = p0, f1 = e1, f2 = e2;
    if (side) { q0 = mxp(b, p0); f1 = mxp(b, e1); f2 = mxp(b, e2); }
    int lo = ( (f1.y < f2.y) ? f1.y : f2.y ) - b.y0, hi = ( (f1.y > f2.y) ? f1.y : f2.y ) - b.y0;
    if (haveP) { hi = f2.y - b.y0; lo = f2.y - b.y0; }
    for (int ws = 4; ws <= b.w / 2; ws++) {
      int W = b.w - ws;
      if ( ( !haveP && (f1.x >= b.x0 + W) ) || (f2.x >= b.x0 + W) ) { continue; }
      for (int H = W; H >= 4; H--) for (int H2 = 0; H2 < 2; H2++) {
        int HH = ( H2 ? (W + (W - H)) : H );
        if ( (HH < 4) || (HH > 3 * W) ) { continue; }
        for (int a = lo - HH + 1; a <= lo; a++) {
          if (a < 0) { continue; }
          int bb = a + HH;
          if (bb <= hi) { continue; }
          if ( haveP && (a == 0) ) { continue; }
          if ( !haveP && (a > 0) && (a < 4) ) { continue; }
          if (haveP) {
            if (ringOK(b, ws, a, bb, 1, q0, f1, f2)) { return 1; }
          } else {
            if (ringOK(b, ws, a, bb, 0, q0, f1, f2)) { return 1; }
          }
        }
      }
    }
  }
  return 0;
}

// Ring for LT and for LS with p inside M: a = 0 only when the ends are low;
// with a > 0 both ends in M and an LC part below... For LT with a > 0 the
// part below M is entered from M's bottom-left and left at its bottom-right
// into the strip (ports of M at its bottom-left and top-right).
static int ring2OK(B b, int ws, int a, int bb, P s, P t) {
  int W = b.w - ws;
  if ( (W < 4) || (ws < 4) || (a < 4) || (bb - a < 4) || (b.h - bb < 4) ) { return 0; }
  B M = bx(b.x0, b.y0 + a, W, bb - a), D = bx(b.x0, b.y0, W, a), S = bx(b.x0 + W, b.y0, ws, b.h);
  B A = bx(b.x0, b.y0 + bb, W, b.h - bb);
  if ( !shapeOK(M.w, M.h) || ((M.w * M.h) % 2) || !inB(M, s) || !inB(M, t) ) { return 0; }
  P o1[2] = { mk(b.x0, b.y0 + a), mk(b.x0 + 1, b.y0 + a) };
  P o2[2] = { mk(b.x0 + W - 1, b.y0 + bb - 1), mk(b.x0 + W - 2, b.y0 + bb - 1) };
  if (!wChild(M, s, t, o1, o2)) { return 0; }
  for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) {
    if (!adm(s, t, o1[i], o2[j])) { continue; }
    int got = 0;
    for (int u = 0; ( !got && (u < 2) ); u++) for (int v = 0; ( !got && (v < 2) ); v++) {
      P d0 = mk(o1[i].x, o1[i].y - 1), d1 = mk(b.x0 + W - 1, b.y0 + u);
      P s0 = mk(b.x0 + W, b.y0 + u), s1 = mk(b.x0 + W, b.y0 + b.h - 1 - v);
      P a0 = mk(b.x0 + W - 1, b.y0 + b.h - 1 - v), a1 = mk(o2[j].x, o2[j].y + 1);
      if ( lcOK(D, d0, d1) && lcOK(S, s0, s1) && lcOK(A, a0, a1) ) { got = 1; }
    }
    if (!got) { return 0; }
  }
  return 1;
}

static int ltRing(B b, P s, P t) {
  for (int side = 0; side < 2; side++) for (int fl = 0; fl < 2; fl++) {
    P f1 = s, f2 = t;
    if (side) { f1 = mxp(b, f1); f2 = mxp(b, f2); }
    if (fl) { f1 = myp(b, f1); f2 = myp(b, f2); }
    int lo = ( (f1.y < f2.y) ? f1.y : f2.y ) - b.y0, hi = ( (f1.y > f2.y) ? f1.y : f2.y ) - b.y0;
    for (int ws = 4; ws <= b.w / 2; ws++) {
      int W = b.w - ws;
      if ( (f1.x >= b.x0 + W) || (f2.x >= b.x0 + W) ) { continue; }
      for (int HH = 4; HH <= 3 * W; HH++) for (int a = lo - HH + 1; a <= lo; a++) {
        if (a < 0) { continue; }
        int bb = a + HH;
        if ( (bb <= hi) || (bb + 4 > b.h) ) { continue; }
        if (a == 0) { if (ringOK(b, ws, 0, bb, 0, f1, f1, f2)) { return 1; } }
        else if (ring2OK(b, ws, a, bb, f1, f2)) { return 1; }
      }
    }
  }
  return 0;
}

// ---- LS ----
static int lsOK(B b, P p, P x) {
  nLS++;
  if ( (b.w < 4) || (b.h < 4) || !inB(b, p) || !inB(b, x) || same(p, x) || !compat(b, p, x) || !nearAnyB(b, p) ) { return 0; }
  if (shapeOK(b.w, b.h)) { return 1; }
  if ( nearAnyB(b, x) && lcOK(b, p, x) ) { return 1; }
  if (b.w > b.h) { return lsOK(tpB(b), tp(p), tp(x)); }
  if (corner_of(b, p) & 2) { return lsOK(b, myp(b, p), myp(b, x)); }
  // top: x in a top part of aspect <= 3
  for (int ht = 3 * b.w; ht >= 4; ht--) {
    int m = b.h - ht;
    if ( (m < 4) || (x.y < b.y0 + m) || !shapeOK(b.w, ht) ) { continue; }
    B lo = bx(b.x0, b.y0, b.w, m), top = bx(b.x0, b.y0 + m, b.w, ht);
    int xs[4] = { b.x0, b.x0 + 1, b.x0 + b.w - 1, b.x0 + b.w - 2 };
    for (int q = 0; q < 4; q++) {
      P j = mk(xs[q], b.y0 + m - 1), j2 = mk(xs[q], b.y0 + m);
      if ( lcOK(lo, p, j) && invS(top, j2, x) ) { return 1; }
    }
  }
  // ring with p inside M (a = 0): mirror so p is near the bottom-left
  {
    P p2 = p, x2 = x;
    if (corner_of(b, p) & 1) { p2 = mxp(b, p); x2 = mxp(b, x); }
    int W0 = b.w;
    for (int ws = 4; ws <= W0 / 2; ws++) {
      int W = W0 - ws;
      if (x2.x >= b.x0 + W) { continue; }
      for (int HH = 4; HH <= 3 * W; HH++) {
        if ( (x2.y >= b.y0 + HH) || (HH + 4 > b.h) ) { continue; }
        if (ringOK(b, ws, 0, HH, 0, p2, p2, x2)) { return 1; }
      }
    }
  }
  // ring with an LC part below M
  if (ringAny(b, 1, p, p, x)) { return 1; }
  // column split: a cut along the long side between p and x; LC column from
  // p to the top, LS column from the top down to x
  {
    P p2 = p, x2 = x;
    if (corner_of(b, p) & 1) { p2 = mxp(b, p); x2 = mxp(b, x); }
    for (int c = 4; c + 4 <= b.w; c++) {
      if (x2.x < b.x0 + c) { continue; }
      B L = bx(b.x0, b.y0, c, b.h), R = bx(b.x0 + c, b.y0, b.w - c, b.h);
      for (int q = 0; q < 2; q++) {
        P j = mk(b.x0 + c - 1, b.y0 + b.h - 1 - q), j2 = mk(b.x0 + c, b.y0 + b.h - 1 - q);
        if ( lcOK(L, p2, j) && lsOK(R, j2, x2) ) { return 1; }
      }
    }
  }
  return 0;
}


// ======== deterministic choices (the rules Lean will use) ========
// LCd: one candidate per level. LSd, LTd: short lists (parity alternatives).

static int clampi(int v, int lo, int hi) { int u = ( (v < hi) ? v : hi ); return ( (u > lo) ? u : lo ); }
static int needCol(B b, P a) { return ( evenB(b) ? (1 - col(a)) : ((b.x0 + b.y0) % 2) ); }

static int lcD(B b, P a, P e) {
  if ( (b.w < 4) || (b.h < 4) || !inB(b, a) || !inB(b, e) || same(a, e) || !compat(b, a, e) ) { return 0; }
  int dist = 0;
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { if ( (i != j) && nearK(b, a, i) && nearK(b, e, j) ) { dist = 1; } }
  if (!dist) { return 0; }
  if (shapeOK(b.w, b.h)) { return 1; }
  if (b.w > b.h) { return lcD(tpB(b), tp(a), tp(e)); }
  int ka = corner_of(b, a);
  if (ka & 2) { return lcD(b, myp(b, a), myp(b, e)); }
  if (ka & 1) { return lcD(b, mxp(b, a), mxp(b, e)); }
  int U = b.w, V = b.h;
  if (e.y >= b.y0 + V - 2) {
    int m = ( (U % 2) ? (V / 2 - (V / 2) % 2) : (V / 2) );
    B L = bx(b.x0, b.y0, U, m), H = bx(b.x0, b.y0 + m, U, V - m);
    int jx = ( (e.x <= b.x0 + 1) ? b.x0 : (b.x0 + U - 2) );
    P j = pickC(mk(jx, b.y0 + m - 1), mk(jx + 1, b.y0 + m - 1), needCol(L, a));
    return ( lcD(L, a, j) && lcD(H, mk(j.x, b.y0 + m), e) );
  }
  int c = ( (V % 2) ? (U / 2 - (U / 2) % 2) : (U / 2) );
  if ( (c < 4) || (U - c < 4) ) { return 0; }
  B L = bx(b.x0, b.y0, c, V), R = bx(b.x0 + c, b.y0, U - c, V);
  P j = pickC(mk(b.x0 + c - 1, b.y0 + V - 1), mk(b.x0 + c - 1, b.y0 + V - 2), needCol(L, a));
  return ( lcD(L, a, j) && lcD(R, mk(b.x0 + c, j.y), e) );
}

// ring O with LCd pieces (same geometry as ringOK)
// fat parts: parts beside a cut, above a band or a ring, and below a ring are at least a
// fixed fraction of the width thick (FAT = 0: the old limits 4 and 8)
static int FAT = 1;
static int abU(int U) { return ( ((U + 2) / 3 > 8) ? ((U + 2) / 3) : 8 ); }
static int thinT(int U) { return ( FAT ? abU(U) : 4 ); }
static int ringPmin(int U) { return ( FAT ? ((U / 6 > 8) ? (U / 6) : 8) : 8 ); }

static int ringOD(B b, int ws, int a, int bb, int haveP, P p0, P e1, P e2) {
  int W = b.w - ws;
  if ( (W < 4) || (ws < 4) || (bb - a < 4) || (b.h - bb < 4) || ((a > 0) && (a < 4)) ) { return 0; }
  B M = bx(b.x0, b.y0 + a, W, bb - a), S = bx(b.x0 + W, b.y0 + a, ws, b.h - a), A = bx(b.x0, b.y0 + bb, W, b.h - bb);
  if ( !shapeOK(M.w, M.h) || ((M.w * M.h) % 2) ) { return 0; }
  P o1[2] = { mk(b.x0 + W - 1, b.y0 + a), mk(b.x0 + W - 1, b.y0 + a + 1) };
  P o2[2] = { mk(b.x0, b.y0 + bb - 1), mk(b.x0 + 1, b.y0 + bb - 1) };
  for (int q0 = 0; q0 < ( haveP ? 2 : 1 ); q0++) {
    P s = e1, t = e2;
    if (haveP) {
      B Bt = bx(b.x0, b.y0, b.w, a);
      P x0c = mk(b.x0 + q0, b.y0 + a - 1);
      if (!lcD(Bt, p0, x0c)) { continue; }
      s = mk(x0c.x, x0c.y + 1);
    }
    if ( !inB(M, s) || !inB(M, t) || !wChild(M, s, t, o1, o2) ) { continue; }
    int ok = 1;
    for (int i = 0; ( ok && (i < 2) ); i++) for (int j = 0; ( ok && (j < 2) ); j++) {
      if (!adm(s, t, o1[i], o2[j])) { continue; }
      int got = 0;
      for (int r = 0; ( !got && (r < 2) ); r++) {
        P r0 = mk(o1[i].x + 1, o1[i].y), r1 = mk(b.x0 + W, b.y0 + b.h - 1 - r);
        if ( lcD(S, r0, r1) && lcD(A, mk(r1.x - 1, r1.y), mk(o2[j].x, o2[j].y + 1)) ) { got = 1; }
      }
      if (!got) { ok = 0; }
    }
    if (ok) { return 1; }
  }
  return 0;
}

static int ringPD(B b, int ws, int a, int bb, P s, P t) {
  int W = b.w - ws;
  if ( (W < 4) || (ws < 4) || (a < 4) || (bb - a < 4) || (b.h - bb < 4) ) { return 0; }
  B M = bx(b.x0, b.y0 + a, W, bb - a), D = bx(b.x0, b.y0, W, a), S = bx(b.x0 + W, b.y0, ws, b.h);
  B A = bx(b.x0, b.y0 + bb, W, b.h - bb);
  if ( !shapeOK(M.w, M.h) || ((M.w * M.h) % 2) || !inB(M, s) || !inB(M, t) ) { return 0; }
  P o1[2] = { mk(b.x0, b.y0 + a), mk(b.x0 + 1, b.y0 + a) };
  P o2[2] = { mk(b.x0 + W - 1, b.y0 + bb - 1), mk(b.x0 + W - 2, b.y0 + bb - 1) };
  if (!wChild(M, s, t, o1, o2)) { return 0; }
  for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) {
    if (!adm(s, t, o1[i], o2[j])) { continue; }
    int got = 0;
    for (int u = 0; ( !got && (u < 2) ); u++) for (int v = 0; ( !got && (v < 2) ); v++) {
      P d0 = mk(o1[i].x, o1[i].y - 1), d1 = mk(b.x0 + W - 1, b.y0 + u);
      P s0 = mk(b.x0 + W, b.y0 + u), s1 = mk(b.x0 + W, b.y0 + b.h - 1 - v);
      P a0 = mk(b.x0 + W - 1, b.y0 + b.h - 1 - v), a1 = mk(o2[j].x, o2[j].y + 1);
      if ( lcD(D, d0, d1) && lcD(S, s0, s1) && lcD(A, a0, a1) ) { got = 1; }
    }
    if (!got) { return 0; }
  }
  return 1;
}

static int DSTEP = 0;
static int lsDc(B b, P p, P x, int c5);
static int lsD(B b, P p, P x) { return lsDc(b, p, x, 1); }
static int lsDc(B b, P p, P x, int c5) {
  if ( (b.w < 4) || (b.h < 4) || !inB(b, p) || !inB(b, x) || same(p, x) || !compat(b, p, x) || !nearAnyB(b, p) ) { return 0; }
  if (shapeOK(b.w, b.h)) { DSTEP = 10; return 1; }
  if (b.w > b.h) { return lsDc(tpB(b), tp(p), tp(x), c5); }
  int kp = corner_of(b, p);
  if (kp & 2) { return lsDc(b, myp(b, p), myp(b, x), c5); }
  if (kp & 1) { return lsDc(b, mxp(b, p), mxp(b, x), c5); }
  int U = b.w, V = b.h, xr = x.x - b.x0, yr = x.y - b.y0;
  // 1. x next to a corner
  if ( nearAnyB(b, x) && lcD(b, p, x) ) { DSTEP = 11; return 1; }
  // 2. top part of height 3U (3U - 1 when U is odd and V even)
  {
    int hts[4] = { 3 * U, 3 * U - 1, V - thinT(U), V - thinT(U) - 1 };
    for (int q = 0; q < 4; q++) {
      int ht = hts[q], m = V - ht;
      if ( (m < thinT(U)) || (yr < m) || (ht > 3 * U) ) { continue; }
      B L = bx(b.x0, b.y0, U, m), T = bx(b.x0, b.y0 + m, U, ht);
      P j = pickC(mk(b.x0 + U - 1, b.y0 + m - 1), mk(b.x0 + U - 2, b.y0 + m - 1), needCol(L, p));
      if ( lcD(L, p, j) && invS(T, mk(j.x, b.y0 + m), x) ) { DSTEP = 12; return 1; }
    }
  }
  int ws0 = ( (U / 4 < 4) ? 4 : (U / 4) );
  int wss[4] = { U / 2, U / 2 + 1, ws0, ws0 + 1 };
  // 3. ring with p in M (x low, left of the strip)
  for (int dw = 0; dw < 4; dw++) {
    int ws = wss[dw], W = U - ws;
    if (xr >= W) { continue; }
    for (int dh = 0; dh < 2; dh++) {
      int H = ( (yr + 1 > W) ? (yr + 1) : W ) + dh;
      if ( (H > 3 * W) || (H + thinT(U) > V) ) { continue; }
      if (ringOD(b, ws, 0, H, 0, p, p, x)) { DSTEP = 13; return 1; }
    }
  }
  // 4. ring with a corner job below M, strip on the side away from x
  {
    int mir = ( xr >= U / 2 );
    P p2 = ( mir ? mxp(b, p) : p ), x2 = ( mir ? mxp(b, x) : x );
    int amin = ( (U + 2) / 3 > 8 ) ? ((U + 2) / 3) : 8;
    for (int dw = 0; dw < 4; dw++) for (int dh = 0; dh < 2; dh++) for (int da = 0; da < 2; da++) {
      int ws = wss[dw], W = U - ws, H = W + dh;
      int a = clampi(yr - H / 2, amin, V - 4 - H) + da;
      if ( (a > yr) || (a + H <= yr) || (a + H + thinT(U) > V) ) { continue; }
      if (ringOD(b, ws, a, a + H, 1, p2, p2, x2)) { DSTEP = 14; return 1; }
    }
  }
  // 5. column split
  for (int dc = 0; ( c5 && (dc < 3) ); dc++) {
    int c = U / 2 + ( (dc == 2) ? -1 : dc );
    if ( (xr < c) || (c < 4) || (U - c < 4) ) { continue; }
    B L = bx(b.x0, b.y0, c, V), R = bx(b.x0 + c, b.y0, U - c, V);
    P j = pickC(mk(b.x0 + c - 1, b.y0 + V - 1), mk(b.x0 + c - 1, b.y0 + V - 2), needCol(L, p));
    if ( lcD(L, p, j) && lsDc(R, mk(b.x0 + c, j.y), x, ( FAT ? 0 : 1 )) ) { DSTEP = 15; return 1; }
  }
  DSTEP = 0;
  return 0;
}

// ---- LT ----
static int ltSplit(B b, P s, P t) {
  P lo = s, hi = t;
  if (s.y > t.y) { lo = t; hi = s; }
  if (lo.y == hi.y) { return 0; }
  int mid = b.h / 2;
  for (int d = 0; d <= b.h; d++) for (int sg = 0; sg < 2; sg++) {
    int m = ( sg ? (mid + d + 1) : (mid - d) );
    if ( (m < 4) || (b.h - m < 4) || (lo.y >= b.y0 + m) || (hi.y < b.y0 + m) ) { continue; }
    B L = bx(b.x0, b.y0, b.w, m), H = bx(b.x0, b.y0 + m, b.w, b.h - m);
    int xs[4] = { b.x0, b.x0 + 1, b.x0 + b.w - 1, b.x0 + b.w - 2 };
    for (int q = 0; q < 4; q++) {
      P j = mk(xs[q], b.y0 + m - 1), j2 = mk(xs[q], b.y0 + m);
      if ( lsOK(L, j, lo) && lsOK(H, j2, hi) ) { return 1; }
    }
  }
  return 0;
}

// band with s in the left column, t in the right column
static int bandOK(B b, P s, P t) {
  int lo = ( (s.y < t.y) ? s.y : t.y ) - b.y0, hi = ( (s.y > t.y) ? s.y : t.y ) - b.y0;
  for (int HH = 4; HH <= b.h - 4; HH++) for (int a = lo - HH + 1; a <= lo; a++) {
    int bb = a + HH;
    if ( (a < 0) || (bb <= hi) || (b.h - bb < 4) ) { continue; }
    if ( (a > 0) && (a < 4) ) { continue; }
    for (int c1 = s.x - b.x0 + 1; c1 <= b.w - 4; c1++) {
      if (c1 < 4) { continue; }
      if (a == 0) {
        // s -> left -> above -> right -> t
        int c2 = c1;
        if (t.x < b.x0 + c2) { continue; }
        B L = bx(b.x0, b.y0, c1, bb), R = bx(b.x0 + c2, b.y0, b.w - c2, bb), A = bx(b.x0, b.y0 + bb, b.w, b.h - bb);
        if ( !shapeOK(L.w, L.h) || !shapeOK(R.w, R.h) ) { continue; }
        for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) {
          P p1 = mk(b.x0 + u, b.y0 + bb - 1), q1 = mk(b.x0 + u, b.y0 + bb);
          P e1 = mk(b.x0 + b.w - 1 - v, b.y0 + bb), g1 = mk(b.x0 + b.w - 1 - v, b.y0 + bb - 1);
          if ( invS(L, p1, s) && lcOK(A, q1, e1) && invS(R, g1, t) ) { return 1; }
        }
        continue;
      }
      for (int c2 = c1 + 4; c2 <= b.w - 4; c2++) {
        if (t.x < b.x0 + c2) { continue; }
        B L = bx(b.x0, b.y0 + a, c1, HH), Mc = bx(b.x0 + c1, b.y0 + a, c2 - c1, HH), R = bx(b.x0 + c2, b.y0 + a, b.w - c2, HH);
        B A = bx(b.x0, b.y0 + bb, b.w, b.h - bb), D = bx(b.x0, b.y0, b.w, a);
        if ( !shapeOK(L.w, L.h) || !shapeOK(Mc.w, Mc.h) || !shapeOK(R.w, R.h) ) { continue; }
        for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) for (int z = 0; z < 2; z++) for (int y = 0; y < 2; y++) {
          P p1 = mk(b.x0 + u, b.y0 + bb - 1), q1 = mk(b.x0 + u, b.y0 + bb);
          P e1 = mk(b.x0 + c2 - 1 - v, b.y0 + bb), m0 = mk(b.x0 + c2 - 1 - v, b.y0 + bb - 1);
          P m1 = mk(b.x0 + c1 + z, b.y0 + a), d0 = mk(b.x0 + c1 + z, b.y0 + a - 1);
          P d1 = mk(b.x0 + b.w - 1 - y, b.y0 + a - 1), g1 = mk(b.x0 + b.w - 1 - y, b.y0 + a);
          if ( invS(L, p1, s) && lsOK(A, q1, e1) && inv1(Mc, m0, m1) && lsOK(D, d1, d0) && invS(R, g1, t) ) { return 1; }
        }
      }
    }
  }
  return 0;
}

static int ltBand(B b, P s, P t) {
  for (int fl = 0; fl < 4; fl++) {
    P f1 = s, f2 = t;
    if (fl & 1) { f1 = myp(b, f1); f2 = myp(b, f2); }
    if (fl & 2) { P q = f1; f1 = f2; f2 = q; }
    if (f1.x < f2.x) { if (bandOK(b, f1, f2)) { return 1; } }
    else { if (bandOK(b, mxp(b, f1), mxp(b, f2))) { return 1; } }
  }
  return 0;
}

static int STEP = 0;
static int ltOK(B b, P s, P t) {
  nLT++;
  if ( (b.w < 4) || (b.h < 4) || !inB(b, s) || !inB(b, t) || same(s, t) || !compat(b, s, t) ) { return 0; }
  if (nearAnyB(b, s)) { STEP = 5; return lsOK(b, s, t); }
  if (nearAnyB(b, t)) { STEP = 5; return lsOK(b, t, s); }
  if (aspOK94(b.w, b.h)) { STEP = 1; return ( (b.w >= 20) && (b.h >= 20) ); }
  if (b.w > b.h) { return ltOK(tpB(b), tp(s), tp(t)); }
  if (ltSplit(b, s, t)) { STEP = 2; return 1; }
  if (ltBand(b, s, t)) { STEP = 3; return 1; }
  if (ltRing(b, s, t)) { STEP = 4; return 1; }
  STEP = 0;
  return 0;
}



// top-level pieces of the step ltD takes (for figures)
typedef struct { char k; B b; } PC;
static PC PCS[16]; static int NPC = 0;
static B mirXB(B o, B q) { return bx(2 * o.x0 + o.w - q.x0 - q.w, q.y0, q.w, q.h); }
static B mirYB(B o, B q) { return bx(q.x0, 2 * o.y0 + o.h - q.y0 - q.h, q.w, q.h); }
static void pc(char k, B q) { if (NPC < 16) { PCS[NPC].k = k; PCS[NPC].b = q; NPC++; } }

// ---- LTd ----
static int ltSplitD(B b, P s, P t) {
  P lo = s, hi = t;
  if (s.y > t.y) { lo = t; hi = s; }
  if (lo.y == hi.y) { return 0; }
  int U = b.w, V = b.h, l = lo.y - b.y0, h = hi.y - b.y0;
  int m0 = clampi(V / 2, l + 1, h);
  int ms[3] = { m0, m0 + 1, m0 - 1 };
  for (int q = 0; q < 3; q++) {
    int m = ms[q];
    if ( (m <= l) || (m > h) || (m < thinT(U)) || (V - m < thinT(U)) ) { continue; }
    B L = bx(b.x0, b.y0, U, m), H = bx(b.x0, b.y0 + m, U, V - m);
    for (int side = 0; side < 2; side++) {
      int jx = ( side ? (b.x0 + U - 2) : b.x0 );
      P j = pickC(mk(jx, b.y0 + m - 1), mk(jx + 1, b.y0 + m - 1), needCol(L, lo));
      if ( lsD(L, j, lo) && lsD(H, mk(j.x, b.y0 + m), hi) ) { NPC = 0; pc('S', L); pc('S', H); return 1; }
    }
  }
  return 0;
}

// band with s.x < t.x (s in the left column), rows [a, a + H)
static int bandD(B b, P s, P t) {
  int U = b.w, V = b.h, l = ( (s.y < t.y) ? s.y : t.y ) - b.y0, h = ( (s.y > t.y) ? s.y : t.y ) - b.y0;
  int sx = s.x - b.x0, tx = t.x - b.x0;
  int H0 = ( (h - l + 1 > U / 3) ? (h - l + 1) : (U / 3) );
  int ab = ( ((U + 2) / 3 > 8) ? ((U + 2) / 3) : 8 );
  if (l <= ab) { H0 = ( (h + 1 > U / 3) ? (h + 1) : (U / 3) ); }
  if (H0 < 4) { H0 = 4; }
  for (int dh = 0; dh < 2; dh++) for (int da = 0; da < 2; da++) {
    int H = H0 + dh;
    int a = ( (l <= ab) ? 0 : (clampi(l - (H - (h - l + 1)) / 2, ab, V - 4 - H) + da) );
    if ( (a == 0) && da ) { continue; }
    if ( (a > l) || (a + H <= h) || (a + H + thinT(U) > V) ) { continue; }
    int cw = ( (H + 2) / 3 < 4 ) ? 4 : ((H + 2) / 3);
    for (int d1 = 0; d1 < 2; d1++) for (int d2 = 0; d2 < 2; d2++) {
      int c1i = ( (U / 3 < tx - cw) ? (U / 3) : (tx - cw) );
      int c1 = ( (sx + 1 > cw) ? (sx + 1) : cw );
      if (c1i > c1) { c1 = c1i; }
      c1 += d1;
      if (a == 0) {
        if ( d2 || (c1 > tx) || (U - c1 < 4) ) { continue; }
        B L = bx(b.x0, b.y0, c1, a + H), R = bx(b.x0 + c1, b.y0, U - c1, a + H), A = bx(b.x0, b.y0 + a + H, U, V - a - H);
        if ( !shapeOK(L.w, L.h) || !shapeOK(R.w, R.h) ) { continue; }
        for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) {
          P p1 = mk(b.x0 + u, b.y0 + H - 1), q1 = mk(b.x0 + u, b.y0 + H);
          P e1 = mk(b.x0 + U - 1 - v, b.y0 + H), g1 = mk(b.x0 + U - 1 - v, b.y0 + H - 1);
          if ( invS(L, p1, s) && lcD(A, q1, e1) && invS(R, g1, t) ) { NPC = 0; pc('S', L); pc('C', A); pc('S', R); return 1; }
        }
        continue;
      }
      int c2i = ( (U - U / 3 > c1 + cw) ? (U - U / 3) : (c1 + cw) );
      int c2 = ( (tx < U - cw) ? tx : (U - cw) );
      if (c2i < c2) { c2 = c2i; }
      c2 -= d2;
      if ( (c2 - c1 < cw) || (c2 > tx) ) { continue; }
      B L = bx(b.x0, b.y0 + a, c1, H), Mc = bx(b.x0 + c1, b.y0 + a, c2 - c1, H), R = bx(b.x0 + c2, b.y0 + a, U - c2, H);
      B A = bx(b.x0, b.y0 + a + H, U, V - a - H), D = bx(b.x0, b.y0, U, a);
      if ( !shapeOK(L.w, L.h) || !shapeOK(Mc.w, Mc.h) || !shapeOK(R.w, R.h) ) { continue; }
      int bb = a + H;
      for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) for (int z = 0; z < 2; z++) for (int y = 0; y < 2; y++) {
        P p1 = mk(b.x0 + u, b.y0 + bb - 1), q1 = mk(b.x0 + u, b.y0 + bb);
        P e1 = mk(b.x0 + c2 - 1 - v, b.y0 + bb), m0 = mk(b.x0 + c2 - 1 - v, b.y0 + bb - 1);
        P m1 = mk(b.x0 + c1 + z, b.y0 + a), d0 = mk(b.x0 + c1 + z, b.y0 + a - 1);
        P d1 = mk(b.x0 + U - 1 - y, b.y0 + a - 1), g1 = mk(b.x0 + U - 1 - y, b.y0 + a);
        if ( invS(L, p1, s) && lsD(A, q1, e1) && inv1(Mc, m0, m1) && lsD(D, d1, d0) && invS(R, g1, t) ) {
          NPC = 0; pc('S', L); pc('S', A); pc('C', Mc); pc('S', D); pc('S', R); return 1;
        }
      }
    }
  }
  return 0;
}

static int ringD(B b, P s, P t) {
  int U = b.w, V = b.h;
  int ws0 = ( (U / 4 < 4) ? 4 : (U / 4) );
  int wss[4] = { U / 2, U / 2 + 1, ws0, ws0 + 1 };
  for (int side = 0; side < 2; side++) {
    P f1 = ( side ? mxp(b, s) : s ), f2 = ( side ? mxp(b, t) : t );
    int l = ( (f1.y < f2.y) ? f1.y : f2.y ) - b.y0, h = ( (f1.y > f2.y) ? f1.y : f2.y ) - b.y0;
    for (int dw = 0; dw < 4; dw++) {
      int ws = wss[dw], W = U - ws;
      if ( (f1.x - b.x0 >= W) || (f2.x - b.x0 >= W) ) { continue; }
      // the two-path box on the bottom side
      for (int dh = 0; dh < 2; dh++) {
        int H = ( (h + 1 > W) ? (h + 1) : W ) + dh;
        if ( (H <= 3 * W) && (H + thinT(U) <= V) && ringOD(b, ws, 0, H, 0, f1, f1, f2) ) {
          NPC = 0; pc('W', bx(b.x0, b.y0, W, H)); pc('C', bx(b.x0 + W, b.y0, ws, V)); pc('C', bx(b.x0, b.y0 + H, W, V - H));
          if (side) { for (int i = 0; i < NPC; i++) { PCS[i].b = mirXB(b, PCS[i].b); } }
          return 1;
        }
      }
      // the two-path box above a corner job, its bottom row below the ends
      for (int dh = 0; dh < 2; dh++) {
        int H = ( (h - l + 2 > W) ? (h - l + 2) : W ) + dh;
        if (H > 3 * W) { continue; }
        for (int da = 0; da < 2; da++) {
          int a = clampi(l - (H - (h - l + 1)) / 2, 8, V - 4 - H);
          if ( (a >= l) && (l - 1 >= 8) ) { a = l - 1; }
          a -= da;
          if ( (a < ringPmin(U)) || (a > l) || (a + H <= h) || (a + H + thinT(U) > V) ) { continue; }
          if (ringPD(b, ws, a, a + H, f1, f2)) {
            NPC = 0; pc('W', bx(b.x0, b.y0 + a, W, H)); pc('C', bx(b.x0, b.y0, W, a)); pc('C', bx(b.x0 + W, b.y0, ws, V));
            pc('C', bx(b.x0, b.y0 + a + H, W, V - a - H));
            if (side) { for (int i = 0; i < NPC; i++) { PCS[i].b = mirXB(b, PCS[i].b); } }
            return 1;
          }
        }
      }
    }
  }
  return 0;
}

static int LDSTEP = 0;
static int ltD(B b, P s, P t) {
  if ( (b.w < 4) || (b.h < 4) || !inB(b, s) || !inB(b, t) || same(s, t) || !compat(b, s, t) ) { return 0; }
  if (nearAnyB(b, s)) { LDSTEP = 5; return lsD(b, s, t); }
  if (nearAnyB(b, t)) { LDSTEP = 5; return lsD(b, t, s); }
  if (aspOK94(b.w, b.h)) { LDSTEP = 1; return ( (b.w >= 20) && (b.h >= 20) ); }
  if (b.w > b.h) { return ltD(tpB(b), tp(s), tp(t)); }
  if (ltSplitD(b, s, t)) { LDSTEP = 2; return 1; }
  for (int fl = 0; fl < 2; fl++) {
    P f1 = ( fl ? myp(b, s) : s ), f2 = ( fl ? myp(b, t) : t );
    if (f1.x < f2.x) { if (bandD(b, f1, f2)) { LDSTEP = 3; if (fl) { for (int i = 0; i < NPC; i++) { PCS[i].b = mirYB(b, PCS[i].b); } } return 1; } }
    else if (f2.x < f1.x) { if (bandD(b, f2, f1)) { LDSTEP = 3; if (fl) { for (int i = 0; i < NPC; i++) { PCS[i].b = mirYB(b, PCS[i].b); } } return 1; } }
    if (ringD(b, f1, f2)) { LDSTEP = 4; if (fl) { for (int i = 0; i < NPC; i++) { PCS[i].b = mirYB(b, PCS[i].b); } } return 1; }
  }
  LDSTEP = 0;
  return 0;
}


// ======== proof conditions (what the Lean completeness proof can use) ========
// invLC: the invariant under which lcGo is proved to succeed.
static int invLC(B b, P a, P e) {
  if ( (b.w < 4) || (b.h < 4) || !inB(b, a) || !inB(b, e) || same(a, e) || !compat(b, a, e) ) { return 0; }
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) {
    if ( (i == j) || !nearK(b, a, i) || !nearK(b, e, j) ) { continue; }
    if (shapeOK(b.w, b.h)) { return 1; }
    int mn = ( (b.w < b.h) ? b.w : b.h );
    if (mn >= 8) { return 1; }
    if ( (b.w < b.h) && (((i >> 1) & 1) != ((j >> 1) & 1)) ) { return 1; }
    if ( (b.h < b.w) && ((i & 1) != (j & 1)) ) { return 1; }
  }
  return 0;
}

// ring O with proof conditions: W child in a frame, and every admissible port
// pair has an ry with both strip and part above satisfying invLC
static int ringOP(int U, int V, int ws, int y0, int H, P s, P t) {
  int W = U - ws;
  if ( (W < 4) || (ws < 4) || (H < 4) || (y0 + H + 4 > V) || !shapeOK(W, H) || ((W * H) % 2) ) { return 0; }
  B M = bx(0, y0, W, H), S = bx(W, y0, ws, V - y0), A = bx(0, y0 + H, W, V - y0 - H);
  if ( !inB(M, s) || !inB(M, t) ) { return 0; }
  P o1[2] = { mk(W - 1, y0), mk(W - 1, y0 + 1) }, o2[2] = { mk(0, y0 + H - 1), mk(1, y0 + H - 1) };
  if (!wChild(M, s, t, o1, o2)) { return 0; }
  for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) {
    if (!adm(s, t, o1[i], o2[j])) { continue; }
    int got = 0;
    for (int r = 0; r < 2; r++) {
      P r1 = mk(W, V - 1 - r);
      if ( invLC(S, mk(W, o1[i].y), r1) && invLC(A, mk(W - 1, r1.y), mk(o2[j].x, y0 + H)) ) { got = 1; }
    }
    if (!got) { return 0; }
  }
  return 1;
}

// LS in its frame (p next to (0,0), U <= V, not shapeOK): which Lean
// candidates satisfy the proof conditions. Returns a bit mask of steps:
// 1 corner, 2 top, 4 ring p in M, 8 ring below, 16 column split.
static int lsPF(int U, int V, P p, P x, int deep);
static int lsPgen(B b, P p, P x, int deep) {
  // general box: frame like lsGo, then lsPF
  if ( (b.w < 4) || (b.h < 4) || !inB(b, p) || !inB(b, x) || same(p, x) || !compat(b, p, x) ) { return 0; }
  if (shapeOK(b.w, b.h)) { return ( nearAnyB(b, p) ? 32 : 0 ); }
  int k = corner_of(b, p);
  if (k < 0) { return 0; }
  // frame: long side vertical, p's corner at the origin
  int sw = ( b.h < b.w );
  P q = mk(p.x - b.x0, p.y - b.y0), y = mk(x.x - b.x0, x.y - b.y0);
  if (k & 1) { q.x = b.w - 1 - q.x; y.x = b.w - 1 - y.x; }
  if (k & 2) { q.y = b.h - 1 - q.y; y.y = b.h - 1 - y.y; }
  int U = b.w, V = b.h;
  if (sw) { q = tp(q); y = tp(y); U = b.h; V = b.w; }
  return lsPF(U, V, q, y, deep);
}
static int lsPF(int U, int V, P p, P x, int deep) {
  B O = bx(0, 0, U, V);
  int mask = 0;
  if ( nearAnyB(O, x) && invLC(O, p, x) ) { mask |= 1; }
  int hts[4] = { 3 * U, 3 * U - 1, V - thinT(U), V - thinT(U) - 1 };
  for (int q = 0; q < 4; q++) {
    int ht = hts[q], m = V - ht;
    if ( (m < thinT(U)) || (ht + 4 > V) || (x.y < m) || (ht > 3 * U) ) { continue; }
    B L = bx(0, 0, U, m), T = bx(0, m, U, ht);
    P j = pickC(mk(U - 1, m - 1), mk(U - 2, m - 1), needCol(L, p));
    if ( invLC(L, p, j) && invS(T, mk(j.x, m), x) ) { mask |= 2; }
  }
  int wss[4] = { U / 2, U / 2 + 1, ( (U / 4 < 4) ? 4 : U / 4 ), ( (U / 4 < 4) ? 4 : U / 4 ) + 1 };
  for (int d = 0; d < 4; d++) for (int dh = 0; dh < 2; dh++) {
    int ws = wss[d], H = ( (x.y + 1 > U - ws) ? (x.y + 1) : (U - ws) ) + dh;
    if ( (x.x + ws < U) && (H <= 3 * (U - ws)) && (H + thinT(U) <= V) && ringOP(U, V, ws, 0, H, p, x) ) { mask |= 4; }
  }
  {
    int mr = ( U / 2 <= x.x );
    P p2 = ( mr ? mk(U - 1 - p.x, p.y) : p ), x2 = ( mr ? mk(U - 1 - x.x, x.y) : x );
    int amin = ( (U + 2) / 3 > 8 ) ? ((U + 2) / 3) : 8;
    for (int d = 0; d < 4; d++) for (int dh = 0; dh < 2; dh++) for (int da = 0; da < 2; da++) {
      int ws = wss[d], H = U - ws + dh;
      int a = clampi(x2.y - H / 2, amin, V - 4 - H) + da;
      if ( !((a <= x2.y) && (x2.y < a + H) && (a + H + thinT(U) <= V)) ) { continue; }
      for (int ex = 0; ex < 2; ex++) {
        if ( invLC(bx(0, 0, U, a), p2, mk(ex, a - 1)) && ringOP(U, V, ws, a, H, mk(ex, a), x2) ) { mask |= 8; }
      }
    }
  }
  if (deep) {
    int cs[3] = { U / 2, U / 2 + 1, U / 2 - 1 };
    for (int q = 0; q < 3; q++) {
      int c = cs[q];
      if ( (c > x.x) || (c < 4) || (c + 4 > U) ) { continue; }
      B L = bx(0, 0, c, V);
      P j = pickC(mk(c - 1, V - 1), mk(c - 1, V - 2), needCol(L, p));
      if ( invLC(L, p, j) && lsPgen(bx(c, 0, U - c, V), mk(c, j.y), x, deep - 1) ) { mask |= 16; }
    }
  }
  return mask;
}


// ======== the selection rule for the LS completeness proof ========
// frame: p next to (0,0), U <= V, V > 3U. Returns the step it picks (1..5) if
// that step's candidate meets the proof conditions, 0 if not.
static int evenOf(int a, int b) { return ( (a % 2 == 0) ? a : b ); }
static int lsTopOK(int U, int V, P p, P x, int *jx2) {
  int ht = ( ((U % 2) == 1) && ((V % 2) == 0) ) ? (3 * U - 1) : (3 * U);
  if (V - ht < thinT(U)) { ht = V - thinT(U); if ( ((U % 2) == 1) && ((thinT(U) % 2) == 1) ) { ht--; } }
  int m = V - ht;
  if (x.y < m) { return 0; }
  B L = bx(0, 0, U, m), T = bx(0, m, U, ht);
  P j = pickC(mk(U - 1, m - 1), mk(U - 2, m - 1), needCol(L, p));
  if (jx2) { *jx2 = j.x; }
  return ( invLC(L, p, j) && invS(T, mk(j.x, m), x) );
}
static int lsRule(int U, int V, P p, P x, int *why) {
  B O = bx(0, 0, U, V);
  int amin = ( (U + 2) / 3 > 8 ) ? ((U + 2) / 3) : 8;
  *why = 0;
  // 1. corner
  for (int k = 1; k < 4; k++) {
    if (nearK(O, x, k)) { *why = 1; return ( invLC(O, p, x) ? 1 : 0 ); }
  }
  // 2. top
  {
    int ht = ( ((U % 2) == 1) && ((V % 2) == 0) ) ? (3 * U - 1) : (3 * U);
    if (V - ht < thinT(U)) { ht = V - thinT(U); if ( ((U % 2) == 1) && ((thinT(U) % 2) == 1) ) { ht--; } }
    int m = V - ht;
    if (x.y >= m) {
      if (lsTopOK(U, V, p, x, 0)) { *why = 2; return 2; }
      if (x.y > m) { *why = 2; return 0; }
      // x on the junction cell: fall through
    }
  }
  int ws0 = ( (U / 4 < 4) ? 4 : U / 4 );
  // 3. ring with a corner job below
  if (x.y >= amin + 3) {
    *why = 3;
    int mr = ( U / 2 <= x.x );
    P p2 = ( mr ? mk(U - 1 - p.x, p.y) : p ), x2 = ( mr ? mk(U - 1 - x.x, x.y) : x );
    int ws = evenOf(U / 2, U / 2 + 1);
    if (x2.x + ws >= U) { ws = evenOf(ws0, ws0 + 1); }
    int W = U - ws;
    int dh = ( (U % 2) == 1 ) ? ( (W % 2) ? 1 : 0 ) : 0;
    int H = W + dh;
    int a0 = clampi(x2.y - H / 2, amin, V - 4 - H);
    int da = ( (U % 2) == 1 ) ? (a0 % 2) : 0;
    int a = a0 + da;
    if ( !((a <= x2.y) && (x2.y < a + H) && (a + H + thinT(U) <= V)) ) { return 0; }
    for (int ex = 0; ex < 2; ex++) {
      if ( invLC(bx(0, 0, U, a), p2, mk(ex, a - 1)) && ringOP(U, V, ws, a, H, mk(ex, a), x2) ) { return 3; }
    }
    return 0;
  }
  // 4. ring with p in the two-path box (near side)
  if (x.x < U / 2) {
    *why = 4;
    int ws = evenOf(U / 2, U / 2 + 1);
    if (x.x + ws >= U - 1) { ws = evenOf(ws0, ws0 + 1); }
    int W = U - ws;
    int H0 = ( (x.y + 1 > W) ? (x.y + 1) : W );
    for (int dh = 0; dh < 2; dh++) {
      int H = H0 + dh;
      if ( ((U % 2) == 1) && (H % 2) ) { continue; }
      if ( (H <= 3 * W) && (H + thinT(U) <= V) && ringOP(U, V, ws, 0, H, p, x) ) { return 4; }
    }
    return 0;
  }
  // 5. column split (far side)
  *why = 5;
  {
    int c = ( ((V % 2) == 1) && ((U / 2) % 2) ) ? (U / 2 - 1) : (U / 2);
    if ( (c > x.x) || (c < 4) || (U - c < 4) ) { return 0; }
    B L = bx(0, 0, c, V);
    P j = pickC(mk(c - 1, V - 1), mk(c - 1, V - 2), needCol(L, p));
    if (!invLC(L, p, j)) { return 0; }
    // R in its frame: j2 at its top left -> mirror y: p at (0,0); x high -> top step
    int UR = U - c;
    P pr = mk(0, V - 1 - j.y), xr = mk(x.x - c, V - 1 - x.y);
    if (compat(bx(0, 0, UR, V), pr, xr) && lsTopOK(UR, V, pr, xr, 0)) { return 5; }
    return 0;
  }
}


// ======== proof conditions for both ends interior (LT) ========
static int invLS(B b, P p, P x) {
  if ( (b.w < 4) || (b.h < 4) || !inB(b, x) || same(p, x) || !compat(b, p, x) || !nearAnyB(b, p) ) { return 0; }
  int mn = ( (b.w < b.h) ? b.w : b.h );
  return ( shapeOK(b.w, b.h) || (mn >= 20) );
}
// ring P with proof conditions (layout P transposed and mirrored)
static int ringPP(int U, int V, int ws, int a, int H, P s, P t) {
  int W = U - ws;
  if ( (W < 4) || (ws < 4) || (a < 4) || (H < 4) || (a + H + 4 > V) || !shapeOK(W, H) || ((W * H) % 2) ) { return 0; }
  B M = bx(0, a, W, H), D = bx(0, 0, W, a), S = bx(W, 0, ws, V), A = bx(0, a + H, W, V - a - H);
  if ( !inB(M, s) || !inB(M, t) ) { return 0; }
  P o1[2] = { mk(0, a), mk(1, a) }, o2[2] = { mk(W - 1, a + H - 1), mk(W - 2, a + H - 1) };
  if (!wChild(M, s, t, o1, o2)) { return 0; }
  for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) {
    if (!adm(s, t, o1[i], o2[j])) { continue; }
    int got = 0;
    for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) {
      if ( invLC(D, mk(o1[i].x, a - 1), mk(W - 1, u)) && invLC(S, mk(W, u), mk(W, V - 1 - v)) &&
           invLC(A, mk(W - 1, V - 1 - v), mk(o2[j].x, a + H)) ) { got = 1; }
    }
    if (!got) { return 0; }
  }
  return 1;
}
// LT frame (U <= V, ends interior): bit mask of proof-OK steps: 1 split, 2 band, 4 ring (bottom), 8 ring P
static int ltPF(int U, int V, P s, P t) {
  int mask = 0;
  {
    P lo = s, hi = t;
    if (s.y > t.y) { lo = t; hi = s; }
    if (lo.y < hi.y) {
      int m0 = clampi(V / 2, lo.y + 1, hi.y);
      int ms[3] = { m0, m0 + 1, m0 - 1 };
      for (int q = 0; q < 3; q++) {
        int m = ms[q];
        if ( (m <= lo.y) || (m > hi.y) || (m < thinT(U)) || (V - m < thinT(U)) ) { continue; }
        B L = bx(0, 0, U, m), H = bx(0, m, U, V - m);
        for (int side = 0; side < 2; side++) {
          int jx = ( side ? (U - 2) : 0 );
          P j = pickC(mk(jx, m - 1), mk(jx + 1, m - 1), needCol(L, lo));
          if ( invLS(L, j, lo) && invLS(H, mk(j.x, m), hi) ) { mask |= 1; }
        }
      }
    }
  }
  // band (bandCan) in both vertical orientations, s left of t
  for (int fl = 0; fl < 2; fl++) {
    P f1 = ( fl ? mk(s.x, V - 1 - s.y) : s ), f2 = ( fl ? mk(t.x, V - 1 - t.y) : t );
    P L1 = f1, R1 = f2;
    if (f1.x > f2.x) { L1 = f2; R1 = f1; }
    if (L1.x == R1.x) { continue; }
    int l = ( (L1.y < R1.y) ? L1.y : R1.y ), h = ( (L1.y > R1.y) ? L1.y : R1.y );
    int H0 = ( (h - l + 1 > U / 3) ? (h - l + 1) : (U / 3) );
    int ab = ( ((U + 2) / 3 > 8) ? ((U + 2) / 3) : 8 );
    if (l <= ab) { H0 = ( (h + 1 > U / 3) ? (h + 1) : (U / 3) ); }
    if (H0 < 4) { H0 = 4; }
    for (int dh = 0; dh < 2; dh++) for (int da = 0; da < 2; da++) {
      int H = H0 + dh;
      int a = ( (l <= ab) ? 0 : (clampi(l - (H - (h - l + 1)) / 2, ab, V - 4 - H) + da) );
      if ( ((a == 0) && da) || (l < a) || (a + H <= h) || (V < a + H + thinT(U)) ) { continue; }
      int cw = ( (H + 2) / 3 < 4 ) ? 4 : ((H + 2) / 3), bb = a + H;
      for (int d1 = 0; d1 < 2; d1++) for (int d2 = 0; d2 < 2; d2++) {
        int c1i = ( (U / 3 < R1.x - cw) ? (U / 3) : (R1.x - cw) );
        int c1 = ( (L1.x + 1 > cw) ? (L1.x + 1) : cw ); if (c1i > c1) { c1 = c1i; } c1 += d1;
        if (a == 0) {
          if ( d2 || (R1.x < c1) || (U < c1 + 4) || !shapeOK(c1, H) || !shapeOK(U - c1, H) ) { continue; }
          for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) {
            if ( invS(bx(0, 0, c1, H), mk(u, H - 1), L1) && invLC(bx(0, H, U, V - H), mk(u, H), mk(U - 1 - v, H)) &&
                 invS(bx(c1, 0, U - c1, H), mk(U - 1 - v, H - 1), R1) ) { mask |= 2; }
          }
        } else {
          int c2i = ( (U - U / 3 > c1 + cw) ? (U - U / 3) : (c1 + cw) );
          int c2 = ( (R1.x < U - cw) ? R1.x : (U - cw) ); if (c2i < c2) { c2 = c2i; } c2 -= d2;
          if ( (c2 < c1 + cw) || (R1.x < c2) || !shapeOK(c1, H) || !shapeOK(c2 - c1, H) || !shapeOK(U - c2, H) ) { continue; }
          for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) for (int z = 0; z < 2; z++) for (int y = 0; y < 2; y++) {
            if ( invS(bx(0, a, c1, H), mk(u, bb - 1), L1) && invLS(bx(0, bb, U, V - bb), mk(u, bb), mk(c2 - 1 - v, bb)) &&
                 inv1(bx(c1, a, c2 - c1, H), mk(c2 - 1 - v, bb - 1), mk(c1 + z, a)) &&
                 invLS(bx(0, 0, U, a), mk(U - 1 - y, a - 1), mk(c1 + z, a - 1)) &&
                 invS(bx(c2, a, U - c2, H), mk(U - 1 - y, a), R1) ) { mask |= 2; }
          }
        }
      }
    }
  }
  // rings (ringCan) in all four mirror frames
  for (int fl = 0; fl < 2; fl++) for (int sd = 0; sd < 2; sd++) {
    P f1 = s, f2 = t;
    if (fl) { f1 = mk(f1.x, V - 1 - f1.y); f2 = mk(f2.x, V - 1 - f2.y); }
    if (sd) { f1 = mk(U - 1 - f1.x, f1.y); f2 = mk(U - 1 - f2.x, f2.y); }
    int l = ( (f1.y < f2.y) ? f1.y : f2.y ), h = ( (f1.y > f2.y) ? f1.y : f2.y );
    int ws0 = ( (U / 4 < 4) ? 4 : U / 4 );
    int wss[4] = { U / 2, U / 2 + 1, ws0, ws0 + 1 };
    for (int d = 0; d < 4; d++) {
      int ws = wss[d], W = U - ws;
      if ( (W <= f1.x) || (W <= f2.x) ) { continue; }
      for (int dh = 0; dh < 2; dh++) {
        int H = ( (h + 1 > W) ? (h + 1) : W ) + dh;
        if ( (H <= 3 * W) && (H + thinT(U) <= V) && ringOP(U, V, ws, 0, H, f1, f2) ) { mask |= 4; }
      }
      for (int dh = 0; dh < 2; dh++) for (int da = 0; da < 2; da++) {
        int H = ( (h - l + 2 > W) ? (h - l + 2) : W ) + dh;
        int a1 = clampi(l - (H - (h - l + 1)) / 2, 8, V - 4 - H);
        int a2 = ( ((l <= a1) && (9 <= l)) ? (l - 1) : a1 );
        int a = a2 - da;
        if ( (H <= 3 * W) && (ringPmin(U) <= a) && (a <= l) && (h < a + H) && (a + H + thinT(U) <= V) && ringPP(U, V, ws, a, H, f1, f2) ) { mask |= 8; }
      }
    }
  }
  return mask;
}


// ======== LT selection rule (proof side) ========
// split candidate: m from Lean's list [m0, m0+1, m0-1] with both pieces of height >= ab
// and the lower piece even when U is odd; side 0 (left junction).
static int ltSplitRule(int U, int V, P s, P t, int *mout) {
  P lo = s, hi = t;
  if (s.y > t.y) { lo = t; hi = s; }
  if (lo.y >= hi.y) { return 0; }
  int ab = ( ((U + 2) / 3 > 8) ? ((U + 2) / 3) : 8 );
  int m0 = clampi(V / 2, lo.y + 1, hi.y);
  int ms[3] = { m0, m0 + 1, m0 - 1 };
  for (int q = 0; q < 3; q++) {
    int m = ms[q];
    if ( (m <= lo.y) || (m > hi.y) || (m < ab) || (V - m < ab) ) { continue; }
    if ( (U % 2 == 1) && (m % 2 == 1) ) { continue; }
    B L = bx(0, 0, U, m), H = bx(0, m, U, V - m);
    int jx = ( ((hi.y == m) && (hi.x <= 1)) ? (U - 2) : 0 );
    P j = pickC(mk(jx, m - 1), mk(jx + 1, m - 1), needCol(L, lo));
    if (mout) { *mout = m; }
    return ( invLS(L, j, lo) && invLS(H, mk(j.x, m), hi) ) ? 1 : -1;
  }
  return 0;
}


// ======== LT rest rule, low part: band touching the bottom ========
// oriented so the ends are nearer the bottom; l <= ab. Witness: H even, d1 = 0,
// u, v by colour. Returns 1 ok, -1 applies but fails, 0 does not apply.
static int ltBandLowRule(int U, int V, P L1, P R1) {
  int l = ( (L1.y < R1.y) ? L1.y : R1.y ), h = ( (L1.y > R1.y) ? L1.y : R1.y );
  int ab = ( ((U + 2) / 3 > 8) ? ((U + 2) / 3) : 8 );
  if (l > ab) { return 0; }
  int H0 = ( (h + 1 > U / 3) ? (h + 1) : (U / 3) ); if (H0 < 4) { H0 = 4; }
  int H = H0 + (H0 % 2);
  int cw = ( (H + 2) / 3 < 4 ) ? 4 : ((H + 2) / 3);
  if ( !((L1.x < R1.x) && (cw <= R1.x) && (L1.x + 1 + cw <= U)) ) { return 0; }
  int c1i = ( (U / 3 < R1.x - cw) ? (U / 3) : (R1.x - cw) );
  int c1 = ( (L1.x + 1 > cw) ? (L1.x + 1) : cw ); if (c1i > c1) { c1 = c1i; }
  if ( (R1.x < c1) || (U < c1 + 4) || !shapeOK(c1, H) || !shapeOK(U - c1, H) || (H + thinT(U) > V) ) { return -1; }
  for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) {
    if ( invS(bx(0, 0, c1, H), mk(u, H - 1), L1) && invLC(bx(0, H, U, V - H), mk(u, H), mk(U - 1 - v, H)) &&
         invS(bx(c1, 0, U - c1, H), mk(U - 1 - v, H - 1), R1) ) { return 1; }
  }
  return -1;
}


// ======== LT rest rule, middle band (a > 0) ========
static int ltBandMidRule(int U, int V, P L1, P R1) {
  int l = ( (L1.y < R1.y) ? L1.y : R1.y ), h = ( (L1.y > R1.y) ? L1.y : R1.y );
  int ab = ( ((U + 2) / 3 > 8) ? ((U + 2) / 3) : 8 );
  if (l <= ab) { return 0; }
  int H0 = ( (h - l + 1 > U / 3) ? (h - l + 1) : (U / 3) ); if (H0 < 4) { H0 = 4; }
  int H = H0 + (H0 % 2);
  int a0 = clampi(l - (H - (h - l + 1)) / 2, ab, V - 4 - H);
  int a = a0 + ( (U % 2 == 1) ? (a0 % 2) : 0 );
  if ( (l < a) || (a + H <= h) || (V < a + H + thinT(U)) ) { return 0; }
  int cw = ( (H + 2) / 3 < 4 ) ? 4 : ((H + 2) / 3), bb = a + H;
  int c1i = ( (U / 3 < R1.x - cw) ? (U / 3) : (R1.x - cw) );
  int c1 = ( (L1.x + 1 > cw) ? (L1.x + 1) : cw ); if (c1i > c1) { c1 = c1i; }
  int c2i = ( (U - U / 3 > c1 + cw) ? (U - U / 3) : (c1 + cw) );
  int c2 = ( (R1.x < U - cw) ? R1.x : (U - cw) ); if (c2i < c2) { c2 = c2i; }
  if ( (c2 < c1 + cw) || (R1.x < c2) || !shapeOK(c1, H) || !shapeOK(c2 - c1, H) || !shapeOK(U - c2, H) ) { return 0; }
  for (int u = 0; u < 2; u++) for (int v = 0; v < 2; v++) for (int z = 0; z < 2; z++) for (int y = 0; y < 2; y++) {
    if ( invS(bx(0, a, c1, H), mk(u, bb - 1), L1) && invLS(bx(0, bb, U, V - bb), mk(u, bb), mk(c2 - 1 - v, bb)) &&
         inv1(bx(c1, a, c2 - c1, H), mk(c2 - 1 - v, bb - 1), mk(c1 + z, a)) &&
         invLS(bx(0, 0, U, a), mk(U - 1 - y, a - 1), mk(c1 + z, a - 1)) &&
         invS(bx(c2, a, U - c2, H), mk(U - 1 - y, a), R1) ) { return 1; }
  }
  return -1;
}


// ======== LT rest rule, rings ========
// oriented frame (ends nearer the bottom), strip side by the ends' columns.
static int ltRingRule(int U, int V, P f1, P f2, int *which) {
  int l = ( (f1.y < f2.y) ? f1.y : f2.y ), h = ( (f1.y > f2.y) ? f1.y : f2.y );
  int mxx = ( (f1.x > f2.x) ? f1.x : f2.x ), mnx = ( (f1.x < f2.x) ? f1.x : f2.x );
  // strip on the side away from the ends: mirror when the ends are on the right
  int mir = ( mnx + mxx > U - 1 );
  P g1 = ( mir ? mk(U - 1 - f1.x, f1.y) : f1 ), g2 = ( mir ? mk(U - 1 - f2.x, f2.y) : f2 );
  int gx = ( (g1.x > g2.x) ? g1.x : g2.x );
  int ws0 = ( (U / 4 < 4) ? 4 : U / 4 );
  int wsA = ( (U / 2) % 2 == 0 ) ? (U / 2) : (U / 2 + 1);
  int wsB = ( ws0 % 2 == 0 ) ? ws0 : (ws0 + 1);
  int ws = ( (gx + 3 <= U - wsA) ? wsA : wsB );
  int W = U - ws;
  int ab = ( ((U + 2) / 3 > 8) ? ((U + 2) / 3) : 8 );
  *which = 0;
  if (l <= ab) {
    *which = 1;
    int H0 = ( (h + 1 > W) ? (h + 1) : W );
    for (int dh = 0; dh < 2; dh++) {
      int H = H0 + dh;
      if ( (U % 2 == 1) && (H % 2 == 1) ) { continue; }
      if ( (H <= 3 * W) && (H + thinT(U) <= V) ) { return ( ringOP(U, V, ws, 0, H, g1, g2) ? 1 : -1 ); }
    }
    return -1;
  }
  *which = 2;
  int H0 = ( (h - l + 2 > W) ? (h - l + 2) : W );
  int H = H0 + ( (U % 2 == 1) ? (H0 % 2) : 0 );
  int a1 = clampi(l - (H - (h - l + 1)) / 2, 8, V - 4 - H);
  int a2 = ( ((l <= a1) && (9 <= l)) ? (l - 1) : a1 );
  for (int da = 0; da < 2; da++) {
    int a = a2 - da;
    if ( (U % 2 == 1) && (a % 2 == 1) ) { continue; }
    if ( (H <= 3 * W) && (ringPmin(U) <= a) && (a <= l) && (h < a + H) && (a + H + thinT(U) <= V) ) {
      return ( ringPP(U, V, ws, a, H, g1, g2) ? 1 : -1 );
    }
  }
  return -1;
}


// ring-first dispatcher check for the rest states: explicit ring condition
// (after mirroring the ends to the left: max column + 3 <= W, W from the
// half strip if that fits, else the quarter strip); margins asserted.
static int ltRingCond(int U, P f1, P f2, int *Wout) {
  int mxx = ( (f1.x > f2.x) ? f1.x : f2.x ), mnx = ( (f1.x < f2.x) ? f1.x : f2.x );
  int mir = ( mnx + mxx > U - 1 );
  int gx = ( mir ? (U - 1 - mnx) : mxx );
  int ws0 = ( (U / 4 < 4) ? 4 : U / 4 );
  int wsA = ( (U / 2) % 2 == 0 ) ? (U / 2) : (U / 2 + 1);
  int wsB = ( ws0 % 2 == 0 ) ? ws0 : (ws0 + 1);
  int ws = ( (gx + 3 <= U - wsA) ? wsA : wsB );
  *Wout = U - ws;
  return ( gx + 3 <= U - ws );
}


// coverage facts for the low band: rest-low states without the ring condition satisfy the
// bandLow_some hypotheses (L1 = smaller x)
static int bandLowHyps(int U, int V, P L1, P R1) {
  int l = ( (L1.y < R1.y) ? L1.y : R1.y ), h = ( (L1.y > R1.y) ? L1.y : R1.y );
  int H0 = ( (h + 1 > U / 3) ? (h + 1) : (U / 3) ); if (H0 < 4) { H0 = 4; }
  int H = H0 + (H0 % 2);
  int cw = ( (H + 2) / 3 < 4 ) ? 4 : ((H + 2) / 3);
  (void)l;
  return ( (L1.x < R1.x) && (cw <= R1.x) && (L1.x + 1 + cw <= U) && (H + 8 <= V) && (H + thinT(U) <= V) && (H <= U) );
}


// coverage facts for the middle band: rest-mid states without the ring condition satisfy the
// bandMid_some hypotheses (hrows, hfit, hA) with d1 = d2 = 0
static int bandMidHyps(int U, int V, P L1, P R1) {
  int l = ( (L1.y < R1.y) ? L1.y : R1.y ), h = ( (L1.y > R1.y) ? L1.y : R1.y );
  int ab = ( ((U + 2) / 3 > 8) ? ((U + 2) / 3) : 8 );
  int H0 = ( (h - l + 1 > U / 3) ? (h - l + 1) : (U / 3) ); if (H0 < 4) { H0 = 4; }
  int H = H0 + (H0 % 2);
  int a0 = clampi(l - (H - (h - l + 1)) / 2, ab, V - 4 - H);
  int a = a0 + ( (U % 2 == 1) ? (a0 % 2) : 0 );
  if ( !((a <= l) && (h < a + H) && (a + H + thinT(U) <= V)) ) { return 0; }
  int cw = ( (H + 2) / 3 < 4 ) ? 4 : ((H + 2) / 3);
  int c1i = ( (U / 3 < R1.x - cw) ? (U / 3) : (R1.x - cw) );
  int c1 = ( (L1.x + 1 > cw) ? (L1.x + 1) : cw ); if (c1i > c1) { c1 = c1i; }
  int c2i = ( (U - U / 3 > c1 + cw) ? (U - U / 3) : (c1 + cw) );
  int c2 = ( (R1.x < U - cw) ? R1.x : (U - cw) ); if (c2i < c2) { c2 = c2i; }
  if ( !((c1 + cw <= c2) && (c2 <= R1.x) && shapeOK(c1, H) && shapeOK(c2 - c1, H) && shapeOK(U - c2, H)) ) { return 0; }
  int D = V - (a + H);
  return ( shapeOK(U, D) || (20 <= D) );
}

static unsigned int st32 = 1;
static double rnd(void) { st32 ^= st32 << 13; st32 ^= st32 >> 17; st32 ^= st32 << 5; return st32 / 4294967296.0; }

int main(int argc, char **argv) {
  if (getenv("TLONG_FAT")) { FAT = atoi(getenv("TLONG_FAT")); }
  if (getenv("TRACE")) { TRACE = 1; }
  if ( (argc >= 8) && !strcmp(argv[1], "one") ) {
    int U = atoi(argv[2]), V = atoi(argv[3]);
    P s = mk(atoi(argv[4]), atoi(argv[5])), t = mk(atoi(argv[6]), atoi(argv[7]));
    B o = bx(0, 0, U, V);
    int r = ltOK(o, s, t);
    printf("lt %d step %d (1 T, 2 split, 3 band, 4 ring) | split %d band %d ring %d | calls LC %ld LS %ld LT %ld\n", r, STEP,
           ltSplit(( (U > V) ? tpB(o) : o ), ( (U > V) ? tp(s) : s ), ( (U > V) ? tp(t) : t )),
           ltBand(( (U > V) ? tpB(o) : o ), ( (U > V) ? tp(s) : s ), ( (U > V) ? tp(t) : t )),
           ltRing(( (U > V) ? tpB(o) : o ), ( (U > V) ? tp(s) : s ), ( (U > V) ? tp(t) : t )), nLC, nLS, nLT);
    return 0;
  }
  if ( (argc >= 8) && !strcmp(argv[1], "ls") ) {
    B o = bx(0, 0, atoi(argv[2]), atoi(argv[3]));
    printf("ls %d\n", lsOK(o, mk(atoi(argv[4]), atoi(argv[5])), mk(atoi(argv[6]), atoi(argv[7]))));
    return 0;
  }
  if ( (argc >= 5) && !strcmp(argv[1], "pexh") ) {
    // every LC (both ends near different corners) or LS (p near a corner) job on U x V
    int U = atoi(argv[3]), V = atoi(argv[4]), lc = !strcmp(argv[2], "lc");
    B o = bx(0, 0, U, V);
    long tot = 0, bad = 0;
    for (int i = 0; i < U * V; i++) for (int j = 0; j < U * V; j++) {
      P p = mk(i % U, i / U), x = mk(j % U, j / U);
      if ( same(p, x) || !compat(o, p, x) || !nearAnyB(o, p) ) { continue; }
      if (lc) {
        int dist = 0;
        for (int a = 0; a < 4; a++) for (int c = 0; c < 4; c++) { if ( (a != c) && nearK(o, p, a) && nearK(o, x, c) ) { dist = 1; } }
        if (!dist) { continue; }
      }
      tot++;
      int r = ( lc ? lcOK(o, p, x) : lsOK(o, p, x) );
      if (!r) { bad++; if (bad <= 10) { printf("FAIL %s %d %d %d %d %d %d\n", argv[2], U, V, p.x, p.y, x.x, x.y); } }
    }
    printf("pexh %s %dx%d jobs %ld fail %ld\n", argv[2], U, V, tot, bad);
    return 0;
  }
  if ( (argc >= 8) && !strcmp(argv[1], "done") ) {
    B o = bx(0, 0, atoi(argv[2]), atoi(argv[3]));
    int r = ltD(o, mk(atoi(argv[4]), atoi(argv[5])), mk(atoi(argv[6]), atoi(argv[7])));
    printf("{\"ok\":%d,\"step\":%d,\"pieces\":[", r, LDSTEP);
    for (int i = 0; i < NPC; i++) { printf("%s[\"%c\",%d,%d,%d,%d]", ( i ? "," : "" ), PCS[i].k, PCS[i].b.x0, PCS[i].b.y0, PCS[i].b.w, PCS[i].b.h); }
    printf("]}\n");
    return 0;
  }
  if ( (argc >= 6) && !strcmp(argv[1], "lsmap") ) {
    // map of proof-OK steps for p = (px, py) on U x V: one character per cell
    int U = atoi(argv[2]), V = atoi(argv[3]);
    P p = mk(atoi(argv[4]), atoi(argv[5]));
    B o = bx(0, 0, U, V);
    for (int y = V - 1; y >= 0; y--) {
      printf("%3d ", y);
      for (int xx = 0; xx < U; xx++) {
        P x = mk(xx, y);
        char ch;
        if (same(p, x)) { ch = 'P'; }
        else if (!compat(o, p, x)) { ch = ' '; }
        else {
          int m = lsPF(U, V, p, x, 2);
          ch = ( (m & 1) ? 'c' : (m & 2) ? 'T' : (m & 8) ? 'b' : (m & 4) ? 'o' : (m & 16) ? '|' : '!' );
          if ( (m & 2) && (m & 8) ) { ch = 'T'; }
        }
        putchar(ch);
      }
      printf("  ");
      for (int xx = 0; xx < U; xx++) {
        P x = mk(xx, y);
        if ( same(p, x) || !compat(o, p, x) ) { putchar(' '); continue; }
        int m = lsPF(U, V, p, x, 2);
        putchar("0123456789abcdefghijklmnopqrstuv"[m & 31]);
      }
      printf("\n");
    }
    return 0;
  }
  if ( (argc >= 4) && !strcmp(argv[1], "ltrule2") ) {
    // ring-first: rest states with the ring condition must pass the ring witness and the
    // margins; rest states without it must pass a band witness
    int U = atoi(argv[2]), V = atoi(argv[3]);
    B o = bx(0, 0, U, V);
    long tot = 0, rest = 0, rg = 0, rgbad = 0, mbad = 0, bd = 0, bdbad = 0;
    int ab = ( ((U + 2) / 3 > 8) ? ((U + 2) / 3) : 8 );
    for (int i = 0; i < U * V; i++) for (int j = i + 1; j < U * V; j++) {
      P s = mk(i % U, i / U), t = mk(j % U, j / U);
      if ( !compat(o, s, t) || nearAnyB(o, s) || nearAnyB(o, t) ) { continue; }
      tot++;
      if (ltSplitRule(U, V, s, t, 0) == 1) { continue; }
      rest++;
      P f1 = s, f2 = t;
      int lo0 = ( (s.y < t.y) ? s.y : t.y ), hi0 = ( (s.y > t.y) ? s.y : t.y );
      if (lo0 > V - 1 - hi0) { f1 = mk(s.x, V - 1 - s.y); f2 = mk(t.x, V - 1 - t.y); }
      int l = ( (f1.y < f2.y) ? f1.y : f2.y ), h = ( (f1.y > f2.y) ? f1.y : f2.y );
      int W;
      if (ltRingCond(U, f1, f2, &W)) {
        int wh, r = ltRingRule(U, V, f1, f2, &wh);
        if (r == 1) { rg++; } else { rgbad++; if (rgbad <= 5) { printf("RINGBAD %d %d %d %d\n", s.x, s.y, t.x, t.y); } }
        // margins the proof will use, on the witness parameters
        int hO = -1;
        for (int dh = 0; dh < 2; dh++) {
          int Hc = ( (h + 1 > W) ? (h + 1) : W ) + dh;
          if ( (hO < 0) && !( ((U % 2) == 1) && (Hc % 2) ) && (h + 2 <= Hc) && (Hc <= 3 * W) && (Hc + thinT(U) <= V) ) { hO = Hc; }
        }
        if (hO >= 0) {
          if (!ringOP(U, V, U - W, 0, hO, ( (f1.x + f2.x > U - 1) ? mk(U - 1 - f1.x, f1.y) : f1 ),
                      ( (f1.x + f2.x > U - 1) ? mk(U - 1 - f2.x, f2.y) : f2 ))) {
            mbad++; if (mbad <= 5) { printf("RINGO-FAIL %d %d %d %d\n", s.x, s.y, t.x, t.y); }
          }
        } else if (0) {
          int H0 = ( (h + 1 > W) ? (h + 1) : W ), H = H0 + ( ((U % 2) == 1) ? (H0 % 2) : 0 );
          if ( !((h + 3 <= H) && (H <= 3 * W) && (H + 4 <= V)) ) { mbad++; if (mbad <= 5) { printf("MARGIN-O %d %d %d %d (h %d W %d H %d)\n", s.x, s.y, t.x, t.y, h, W, H); } }
        } else {
          int H0 = ( (h - l + 2 > W) ? (h - l + 2) : W ), H = H0 + ( (U % 2 == 1) ? (H0 % 2) : 0 );
          int a1 = clampi(l - (H - (h - l + 1)) / 2, 8, V - 4 - H);
          int a2 = ( ((l <= a1) && (9 <= l)) ? (l - 1) : a1 );
          int a = a2 - ( ((U % 2) == 1) ? (a2 % 2) : 0 );
          if ( !((a + 1 <= l) && (h + 2 <= a + H) && (ringPmin(U) <= a) && (H <= 3 * W) && (a + H + thinT(U) <= V) &&
                 ((W <= 3 * (V - a - H)) || (8 <= V - a - H))) ) {
            mbad++; if (mbad <= 5) { printf("MARGIN-P %d %d %d %d (l %d h %d W %d H %d a %d)\n", s.x, s.y, t.x, t.y, l, h, W, H, a); }
          }
        }
      } else {
        P L1 = ( (f1.x <= f2.x) ? f1 : f2 ), R1 = ( (f1.x <= f2.x) ? f2 : f1 );
        if ( (l > ab) && !bandMidHyps(U, V, L1, R1) ) { mbad++; if (mbad <= 5) { printf("BANDMIDHYP %d %d %d %d (l %d h %d)\n", s.x, s.y, t.x, t.y, l, h); } }
        if ( (l <= ab) && !bandLowHyps(U, V, L1, R1) ) { mbad++; if (mbad <= 5) { printf("BANDLOWHYP %d %d %d %d (h %d)\n", s.x, s.y, t.x, t.y, h); } }
        int r = ( (l <= ab) ? ltBandLowRule(U, V, L1, R1) : ltBandMidRule(U, V, L1, R1) );
        if (r == 1) { bd++; } else { bdbad++; if (bdbad <= 5) { printf("BANDBAD(%d) %d %d %d %d\n", r, s.x, s.y, t.x, t.y); } }
      }
    }
    printf("ltrule2 %dx%d states %ld rest %ld ring %ld bad %ld marginBad %ld band %ld bad %ld\n", U, V, tot, rest, rg, rgbad, mbad, bd, bdbad);
    return 0;
  }
  if ( (argc >= 4) && !strcmp(argv[1], "ltrule") ) {
    // split rule: where it applies it must succeed; where it does not, count states and their PF masks
    int U = atoi(argv[2]), V = atoi(argv[3]);
    B o = bx(0, 0, U, V);
    long tot = 0, sp = 0, spbad = 0, rest = 0, restNone = 0, restB = 0, restR = 0, bl = 0, blbad = 0, bm = 0, bmbad = 0, rg = 0, rgbad = 0;
    for (int i = 0; i < U * V; i++) for (int j = i + 1; j < U * V; j++) {
      P s = mk(i % U, i / U), t = mk(j % U, j / U);
      if ( !compat(o, s, t) || nearAnyB(o, s) || nearAnyB(o, t) ) { continue; }
      tot++;
      int r = ltSplitRule(U, V, s, t, 0);
      if (r == 1) { sp++; continue; }
      if (r == -1) { spbad++; if (spbad <= 5) { printf("SPLITBAD %d %d %d %d\n", s.x, s.y, t.x, t.y); } continue; }
      rest++;
      {
        P f1 = s, f2 = t;
        int lo0 = ( (s.y < t.y) ? s.y : t.y ), hi0 = ( (s.y > t.y) ? s.y : t.y );
        if (lo0 > V - 1 - hi0) { f1 = mk(s.x, V - 1 - s.y); f2 = mk(t.x, V - 1 - t.y); }
        P L1 = ( (f1.x <= f2.x) ? f1 : f2 ), R1 = ( (f1.x <= f2.x) ? f2 : f1 );
        int r2 = ltBandLowRule(U, V, L1, R1);
        if (r2 == 1) { bl++; continue; }
        if (r2 == -1) { blbad++; if (blbad <= 5) { printf("BANDLOWBAD %d %d %d %d\n", s.x, s.y, t.x, t.y); } continue; }
        int r3 = ltBandMidRule(U, V, L1, R1);
        if (r3 == 1) { bm++; continue; }
        if (r3 == -1) { bmbad++; if (bmbad <= 5) { printf("BANDMIDBAD %d %d %d %d\n", s.x, s.y, t.x, t.y); } continue; }
        int wh, r4 = ltRingRule(U, V, f1, f2, &wh);
        if (r4 == 1) { rg++; continue; }
        rgbad++; if (rgbad <= 8) { printf("RINGBAD(%s) %d %d %d %d (oriented %d %d %d %d)\n", ( (wh == 1) ? "O" : "P" ), s.x, s.y, t.x, t.y, f1.x, f1.y, f2.x, f2.y); }
        continue;
      }
      int m = ltPF(U, V, s, t);
      if (m & 2) { restB++; } else if (m & 12) { restR++; } else { restNone++; if (restNone <= 5) { printf("RESTNONE %d %d %d %d mask %d\n", s.x, s.y, t.x, t.y, m); } }
    }
    printf("ltrule %dx%d states %ld split %ld splitBad %ld rest %ld: bandLow %ld bad %ld bandMid %ld bad %ld ring %ld bad %ld\n", U, V, tot, sp, spbad, rest, bl, blbad, bm, bmbad, rg, rgbad);
    return 0;
  }
  if ( (argc >= 6) && !strcmp(argv[1], "ldmap") ) {
    // the step the deterministic rules (ltD, mirrors Lean longPath) take for every t, s fixed:
    // S cut, b band touching an end, m band with a part on each side, o ring at an end,
    // p ring with a corner job beyond it, k one-interior job (t next to a corner),
    // '.' not colour-compatible, '!' no path, X s itself. Rows printed top first.
    int U = atoi(argv[2]), V = atoi(argv[3]);
    P s = mk(atoi(argv[4]), atoi(argv[5]));
    B o = bx(0, 0, U, V);
    for (int y = V - 1; y >= 0; y--) {
      for (int x = 0; x < U; x++) {
        P t = mk(x, y);
        char ch;
        if (same(s, t)) { ch = 'X'; }
        else if (!compat(o, s, t)) { ch = '.'; }
        else {
          NPC = 0; LDSTEP = 0;
          int r = ltD(o, s, t);
          if (!r) { ch = '!'; }
          else if (LDSTEP == 5) { ch = 'k'; }
          else if (LDSTEP == 2) { ch = 'S'; }
          else if (LDSTEP == 3) { ch = ( (NPC == 3) ? 'b' : 'm' ); }
          else if (LDSTEP == 4) { ch = ( (NPC == 3) ? 'o' : 'p' ); }
          else { ch = '?'; }
        }
        putchar(ch);
      }
      putchar('\n');
    }
    return 0;
  }
  if ( (argc >= 6) && !strcmp(argv[1], "ltmap") ) {
    // proof-OK steps for every t, with s fixed: S split, b band, o ring bottom, r ring P, '!' none
    int U = atoi(argv[2]), V = atoi(argv[3]);
    P s = mk(atoi(argv[4]), atoi(argv[5]));
    B o = bx(0, 0, U, V);
    int y0 = ( (argc >= 8) ? atoi(argv[6]) : 0 ), y1 = ( (argc >= 8) ? atoi(argv[7]) : V - 1 );
    for (int y = y1; y >= y0; y--) {
      printf("%3d ", y);
      for (int x = 0; x < U; x++) {
        P t = mk(x, y);
        char ch;
        if (same(s, t)) { ch = 'X'; }
        else if ( !compat(o, s, t) || nearAnyB(o, t) ) { ch = ' '; }
        else {
          int m = ltPF(U, V, s, t);
          ch = ( (m & 1) ? 'S' : (m & 2) ? 'b' : (m & 4) ? 'o' : (m & 8) ? 'r' : '!' );
        }
        putchar(ch);
      }
      printf("\n");
    }
    return 0;
  }
  if ( (argc >= 4) && !strcmp(argv[1], "ltsplit") ) {
    // LT states (ends interior) where the split meets the proof conditions, vs. where the deterministic rules use split
    int U = atoi(argv[2]), V = atoi(argv[3]);
    B o = bx(0, 0, U, V);
    long tot = 0, spl = 0, nospl = 0, nosplDet = 0;
    for (int i = 0; i < U * V; i++) for (int j = i + 1; j < U * V; j++) {
      P s = mk(i % U, i / U), t = mk(j % U, j / U);
      if ( !compat(o, s, t) || nearAnyB(o, s) || nearAnyB(o, t) ) { continue; }
      tot++;
      int m = ltPF(U, V, s, t);
      if (m & 1) { spl++; }
      else {
        nospl++;
        if (!m) { nosplDet++; if (nosplDet <= 8) { printf("NO-PF %d %d %d %d\n", s.x, s.y, t.x, t.y); } }
      }
    }
    printf("ltsplit %dx%d states %ld splitPF %ld noSplitPF %ld (no PF step at all %ld)\n", U, V, tot, spl, nospl, nosplDet);
    return 0;
  }
  if ( (argc >= 6) && !strcmp(argv[1], "lsrule") ) {
    // the LS selection rule on all jobs, U in [U0, U1], V in (3U, 3U + DV] and a few larger
    int U0 = atoi(argv[2]), U1 = atoi(argv[3]), DV = atoi(argv[4]), BIG = atoi(argv[5]);
    long tot = 0, bad = 0, cnt[6] = { 0 };
    for (int U = U0; U <= U1; U++) {
      int Vs[64], nv = 0;
      for (int d = 1; d <= DV; d++) { Vs[nv++] = 3 * U + d; }
      for (int k = 0; k < BIG; k++) { Vs[nv++] = (4 + k) * U + (k % 3); }
      for (int vi = 0; vi < nv; vi++) {
        int V = Vs[vi];
        B o = bx(0, 0, U, V);
        P ps[3] = { mk(0, 0), mk(1, 0), mk(0, 1) };
        for (int q = 0; q < 3; q++) for (int i = 0; i < U * V; i++) {
          P p = ps[q], x = mk(i % U, i / U);
          if ( same(p, x) || !compat(o, p, x) ) { continue; }
          tot++;
          int why, r = lsRule(U, V, p, x, &why);
          if (r) { cnt[r]++; }
          else { bad++; if (bad <= 15) { printf("RULEFAIL %d %d p %d %d x %d %d step %d (pf mask %d)\n", U, V, p.x, p.y, x.x, x.y, why, lsPF(U, V, p, x, 2)); } }
        }
      }
    }
    printf("lsrule U %d..%d jobs %ld fail %ld | corner %ld top %ld ringBelow %ld ring0 %ld column %ld\n", U0, U1, tot, bad, cnt[1], cnt[2], cnt[3], cnt[4], cnt[5]);
    return 0;
  }
  if ( (argc >= 4) && !strcmp(argv[1], "lspf") ) {
    // every LS job in the frame (p next to (0,0)) on U x V: steps satisfying the proof conditions
    int U = atoi(argv[2]), V = atoi(argv[3]);
    B o = bx(0, 0, U, V);
    long tot = 0, none = 0, cnt[64] = { 0 };
    P ps[3] = { mk(0, 0), mk(1, 0), mk(0, 1) };
    for (int q = 0; q < 3; q++) for (int i = 0; i < U * V; i++) {
      P p = ps[q], x = mk(i % U, i / U);
      if ( same(p, x) || !compat(o, p, x) ) { continue; }
      tot++;
      int m = lsPF(U, V, p, x, 2);
      cnt[m]++;
      if (!m) { none++; if (none <= 10) { printf("NOPF %d %d p %d %d x %d %d\n", U, V, p.x, p.y, x.x, x.y); } }
    }
    printf("lspf %dx%d jobs %ld none %ld |", U, V, tot, none);
    for (int m = 1; m < 64; m++) { if (cnt[m]) { printf(" %d:%ld", m, cnt[m]); } }
    printf("\n");
    return 0;
  }
  if ( (argc >= 4) && !strcmp(argv[1], "dexh") ) {
    int U = atoi(argv[2]), V = atoi(argv[3]);
    B o = bx(0, 0, U, V);
    long tot = 0, cnt[6] = { 0 }, bad = 0;
    for (int i = 0; i < U * V; i++) for (int j = i + 1; j < U * V; j++) {
      P s = mk(i % U, i / U), t = mk(j % U, j / U);
      if (!compat(o, s, t)) { continue; }
      tot++;
      int r = ltD(o, s, t);
      if (r) { cnt[LDSTEP]++; }
      else { bad++; if (bad <= 12) { printf("DFAIL %d %d %d %d %d %d (exists %d)\n", U, V, s.x, s.y, t.x, t.y, ltOK(o, s, t)); fflush(stdout); } }
    }
    printf("dexh %dx%d states %ld fail %ld split %ld band %ld ring %ld one-near-corner %ld\n", U, V, tot, bad, cnt[2], cnt[3], cnt[4], cnt[5]);
    return 0;
  }
  if ( (argc >= 5) && !strcmp(argv[1], "dpexh") ) {
    int U = atoi(argv[3]), V = atoi(argv[4]), lc = !strcmp(argv[2], "lc");
    B o = bx(0, 0, U, V);
    long tot = 0, bad = 0, cnt[16] = { 0 };
    for (int i = 0; i < U * V; i++) for (int j = 0; j < U * V; j++) {
      P p = mk(i % U, i / U), x = mk(j % U, j / U);
      if ( same(p, x) || !compat(o, p, x) || !nearAnyB(o, p) ) { continue; }
      if (lc) {
        int dist = 0;
        for (int a = 0; a < 4; a++) for (int c = 0; c < 4; c++) { if ( (a != c) && nearK(o, p, a) && nearK(o, x, c) ) { dist = 1; } }
        if (!dist) { continue; }
      }
      tot++;
      int r = ( lc ? lcD(o, p, x) : lsD(o, p, x) );
      if (!lc && r) { cnt[DSTEP]++; }
      if (!r) { bad++; if (bad <= 8) { printf("DFAIL %s %d %d %d %d %d %d (exists %d)\n", argv[2], U, V, p.x, p.y, x.x, x.y, ( lc ? lcOK(o, p, x) : lsOK(o, p, x) )); } }
    }
    printf("dpexh %s %dx%d jobs %ld fail %ld | corner %ld top %ld ringP0 %ld ringBelow %ld cols %ld\n", argv[2], U, V, tot, bad, cnt[11], cnt[12], cnt[13], cnt[14], cnt[15]);
    return 0;
  }
  if ( (argc >= 8) && !strcmp(argv[1], "rand") ) {
    st32 = (unsigned int)atoi(argv[2]) * 2654435761u; if (!st32) { st32 = 1; }
    long CNT = atol(argv[3]); int MINS = atoi(argv[4]), MAXS = atoi(argv[5]);
    int ALO = atoi(argv[6]), AHI = atoi(argv[7]);
    long tot = 0, cnt[6] = { 0, 0, 0, 0, 0, 0 }, nshow = 0;
    while (tot < CNT) {
      int U = MINS + (int)(rnd() * (MAXS - MINS + 1));
      double asp = (ALO + rnd() * (AHI - ALO)) / 10.0;
      int V = (int)(U * asp + 0.5);
      if (V < 4) { continue; }
      B o = bx(0, 0, U, V);
      P s = mk((int)(rnd() * U), (int)(rnd() * V)), t = mk((int)(rnd() * U), (int)(rnd() * V));
      if ( same(s, t) || !compat(o, s, t) ) { continue; }
      tot++;
      int r = ltOK(o, s, t);
      cnt[r ? STEP : 0]++;
      if ( !r && (nshow < 30) ) { nshow++; printf("FAIL %d %d %d %d %d %d\n", U, V, s.x, s.y, t.x, t.y); fflush(stdout); }
    }
    printf("states %ld fail %ld T %ld split %ld band %ld ring %ld one-near-corner %ld | calls LC %ld LS %ld LT %ld\n", tot, cnt[0], cnt[1], cnt[2], cnt[3], cnt[4], cnt[5], nLC, nLS, nLT);
    return 0;
  }
  if ( (argc >= 4) && !strcmp(argv[1], "exh") ) {
    int U = atoi(argv[2]), V = atoi(argv[3]);
    B o = bx(0, 0, U, V);
    long tot = 0, cnt[6] = { 0, 0, 0, 0, 0, 0 }, nshow = 0;
    for (int i = 0; i < U * V; i++) for (int j = i + 1; j < U * V; j++) {
      P s = mk(i % U, i / U), t = mk(j % U, j / U);
      if (!compat(o, s, t)) { continue; }
      tot++;
      int r = ltOK(o, s, t);
      cnt[r ? STEP : 0]++;
      if ( !r && (nshow < 30) ) { nshow++; printf("FAIL %d %d %d %d %d %d\n", U, V, s.x, s.y, t.x, t.y); fflush(stdout); }
    }
    printf("exh %dx%d states %ld fail %ld T %ld split %ld band %ld ring %ld one-near-corner %ld\n", U, V, tot, cnt[0], cnt[1], cnt[2], cnt[3], cnt[4], cnt[5]);
    return 0;
  }
  fprintf(stderr, "usage: tlong one U V sx sy tx ty | tlong rand SEED COUNT MINS MAXS ASPLO ASPHI | tlong exh U V\n");
  return 1;
}
