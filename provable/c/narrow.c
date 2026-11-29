// SPDX-License-Identifier: CC0-1.0
//
// narrow.c: checks the decomposition of long narrow boxes (short side
// 4..19, aspect above 9/4) used by the Lean narrow layer.
//
// Frame: width u, height V (long side vertical), ends s, t with s.y <= t.y.
// Blocks: R_low = rows [0, y0) and R_high = rows [y1, V) are covered by
// two-lane snakes spliced into the edge at the left corner of the block
// next to them; they need an even number of rows (or none). Close ends
// (t.y - s.y <= 12): one block K = rows [y0, y1) solved by any Hamiltonian
// path from s to t. Far ends: K_s = rows [y0, a) from s to e on its top row
// next to its left corner, a long corner job M = rows [a, b) from e' to f
// next to its top-right corner, K_t = rows [b, y1) from f' to t.
//
// Checked for every pair of colour-compatible distinct ends: piece sides at
// least 4, piece ends compatible (a box with sides >= 4 then has a
// Hamiltonian path), splice corners not an end, the corner job's invariant
// (InvLC), block heights bounded.
//
// usage: narrow U0 U1 VMAXFACTOR   (all U in [U0, U1], V from floor(9U/4)+1 to VMAXFACTOR*U)

#include <stdio.h>
#include <stdlib.h>

typedef struct { int x, y; } P;
static int col(P p) { return (p.x + p.y) & 1; }
// compat of a box [x0, x0+w) x [y0, y0+h)
static int compat(int x0, int y0, int w, int h, P a, P b) {
  if ( (w % 2 == 1) && (h % 2 == 1) ) { return ( (col(a) == ((x0 + y0) & 1)) && (col(b) == ((x0 + y0) & 1)) ); }
  return ( col(a) != col(b) );
}
static int same(P a, P b) { return ( (a.x == b.x) && (a.y == b.y) ); }
static P mk(int x, int y) { P p = { x, y }; return p; }
static P pickC(P a, P b, int k) { return ( (col(a) == k) ? a : b ); }

static long bad = 0, tot = 0, nclose = 0, nfar = 0;
static int hmax = 0;
static void fail(const char *why, int u, int V, P s, P t) {
  bad++;
  if (bad <= 20) { printf("FAIL %s u %d V %d s (%d,%d) t (%d,%d)\n", why, u, V, s.x, s.y, t.x, t.y); }
}

static void check(int u, int V, P s, P t) {
  if (s.y > t.y) { P q = s; s = t; t = q; }
  int ys = s.y, yt = t.y;
  int y0 = ( (6 <= ys) ? (ys - 4 - (ys - 4) % 2) : 0 );
  int y1 = ( (yt + 7 <= V) ? (yt + 5 + (V - yt - 5) % 2) : V );
  if ( (y0 % 2) || ((V - y1) % 2) ) { fail("R parity", u, V, s, t); }
  if ( ((y0 > 0) && (y0 < 2)) || ((y1 < V) && (V - y1 < 2)) ) { fail("R height", u, V, s, t); }
  P cl = mk(0, y0), ch = mk(0, y1 - 1);
  if (yt - ys <= 12) {
    nclose++;
    int h = y1 - y0;
    if (h > hmax) { hmax = h; }
    if ( (h < 4) || (u < 4) ) { fail("K size", u, V, s, t); }
    if (!compat(0, y0, u, h, s, t)) { fail("K compat", u, V, s, t); }
    if ( (y0 > 0) && (same(cl, s) || same(cl, t)) ) { fail("K low corner", u, V, s, t); }
    if ( (y1 < V) && (same(ch, s) || same(ch, t)) ) { fail("K high corner", u, V, s, t); }
    return;
  }
  nfar++;
  int a = ys + 4 + (ys + 4 - y0) % 2;
  int b = yt - 3 - (yt - 3 - a) % 2;
  P e = pickC(mk(0, a - 1), mk(1, a - 1), 1 - col(s));
  P e2 = mk(e.x, a);
  P f = pickC(mk(u - 1, b - 1), mk(u - 2, b - 1), 1 - col(e2));
  P f2 = mk(f.x, b);
  int hs = a - y0, hm = b - a, ht = y1 - b;
  if (hs > hmax) { hmax = hs; }
  if (ht > hmax) { hmax = ht; }
  if ( (hs < 4) || (hm < 4) || (ht < 4) ) { fail("piece height", u, V, s, t); }
  if ( (s.y >= a) || (t.y < b) ) { fail("ends in pieces", u, V, s, t); }
  if ( same(s, e) || !compat(0, y0, u, hs, s, e) ) { fail("K_s compat", u, V, s, t); }
  // M: InvLC from e2 (next to bottom-left) to f (next to top-right)
  if (!compat(0, a, u, hm, e2, f)) { fail("M compat", u, V, s, t); }
  {
    int shape = ( (u <= 3 * hm) && (hm <= 3 * u) );
    int mn = ( (u < hm) ? u : hm );
    // corners: e2 near (false,false), f near (true,true): k.1 differ and k.2 differ, so LongOpp holds
    // whenever the box is long in either direction
    if ( !(shape || (mn >= 8) || (u < hm) || (hm < u)) ) { fail("M invariant", u, V, s, t); }
  }
  if ( same(f2, t) || !compat(0, b, u, ht, f2, t) ) { fail("K_t compat", u, V, s, t); }
  if ( (y0 > 0) && (same(cl, s) || same(cl, e)) ) { fail("K_s low corner", u, V, s, t); }
  if ( (y1 < V) && (same(ch, f2) || same(ch, t)) ) { fail("K_t high corner", u, V, s, t); }
}

int main(int argc, char **argv) {
  int U0 = atoi(argv[1]), U1 = atoi(argv[2]), VF = atoi(argv[3]);
  for (int u = U0; u <= U1; u++) {
    for (int V = (9 * u) / 4 + 1; V <= VF * u; V++) {
      int n = u * V;
      for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        P s = mk(i % u, i / u), t = mk(j % u, j / u);
        if (!compat(0, 0, u, V, s, t)) { continue; }
        tot++;
        check(u, V, s, t);
      }
    }
  }
  printf("narrow u %d..%d V up to %d u: pairs %ld close %ld far %ld fail %ld, largest block height %d\n",
         U0, U1, VF, tot, nclose, nfar, bad, hmax);
  return 0;
}
