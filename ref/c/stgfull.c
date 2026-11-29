// SPDX-License-Identifier: CC0-1.0
// Dedicated to the public domain under CC0 1.0 Universal.
//
// stgfull.c: reference implementation of the st-Gilbert path stgFull of
// the Lean development (lean/StGilbert/FullMain.lean), for any box and any
// two distinct cells. A transcription of ../js/stgfull.js, which follows the
// Lean definitions name by name; natural-number subtraction is truncated at
// 0 (`sub`). A function `go` of the Lean code (a job function with fuel n)
// is passed here as its fuel.
//
// Paths are allocated from an arena; `NULL` is `none`. The arena is rolled
// back after a candidate step that fails, and emptied after each call of
// `stgilbert`.

#include <stdarg.h>
#include <stdlib.h>
#include <string.h>

#include "stgfull.h"
#include "stgfull_tables.h"

// ---------------------------------------------------------------------------
// Arena

typedef struct chunk { struct chunk *prev; size_t used, cap; char data[]; } chunk;
typedef struct { chunk *c; size_t used; } amark_t;

static chunk *g_top = NULL;

static void *aalloc(size_t n) {
  n = (n + 15) & ~(size_t)15;
  if ( (g_top == NULL) || (g_top->used + n > g_top->cap) ) {
    size_t cap = ( (n > ((size_t)1 << 22)) ? n : ((size_t)1 << 22) );
    chunk *c = (chunk *)malloc(sizeof(chunk) + cap);
    if (c == NULL) { abort(); }
    c->prev = g_top; c->used = 0; c->cap = cap;
    g_top = c;
  }
  void *p = g_top->data + g_top->used;
  g_top->used += n;
  return p;
}

static amark_t amark(void) {
  amark_t m = { g_top, (g_top ? g_top->used : 0) };
  return m;
}

static void arelease(amark_t m) {
  while (g_top != m.c) {
    chunk *p = g_top->prev;
    free(g_top);
    g_top = p;
  }
  if (g_top) { g_top->used = m.used; }
}

// ---------------------------------------------------------------------------
// Natural numbers, cells, boxes (Basic.lean, Inv.lean)

typedef struct { int x, y; } cell;
typedef struct { int n; cell *c; } path;
typedef struct { path *p1, *p2; int t; } zres;
typedef struct { int x0, y0, w, h; } box;
typedef struct { int a, b; } kk;

static inline int sub(int a, int b) { return ( (a > b) ? (a - b) : 0 ); }
static inline int imin(int a, int b) { return ( (a < b) ? a : b ); }
static inline int imax(int a, int b) { return ( (a > b) ? a : b ); }
static inline cell C(int x, int y) { cell p = { x, y }; return p; }
static inline int ceq(cell p, cell q) { return ( (p.x == q.x) && (p.y == q.y) ); }
static inline int col(cell p) { return (p.x + p.y) % 2; }
static inline cell cswap(cell p) { return C(p.y, p.x); }
static inline box BX(int x0, int y0, int w, int h) { box B = { x0, y0, w, h }; return B; }
static inline box boxO(int U, int V) { return BX(0, 0, U, V); }
static inline int mem(box B, cell p) { return ( (B.x0 <= p.x) && (p.x < B.x0 + B.w) && (B.y0 <= p.y) && (p.y < B.y0 + B.h) ); }
static inline int evenB(box B) { return ( ((B.w * B.h) % 2) == 0 ); }
static inline box boxT(box B) { return BX(B.y0, B.x0, B.h, B.w); }
static inline cell crefl(box B, cell p) { return C(sub(2 * B.x0 + B.w, p.x + 1), p.y); }
static inline cell creflY(box B, cell p) { return C(p.x, sub(2 * B.y0 + B.h, p.y + 1)); }

static int adj(cell p, cell q) {
  return ( ( (p.y == q.y) && ((q.x == p.x + 1) || (p.x == q.x + 1)) ) ||
           ( (p.x == q.x) && ((q.y == p.y + 1) || (p.y == q.y + 1)) ) );
}

static int compat(box B, cell a, cell b) {
  if ( ((B.w % 2) == 1) && ((B.h % 2) == 1) ) {
    int c0 = (B.x0 + B.y0) % 2;
    return ( (col(a) == c0) && (col(b) == c0) );
  }
  return ( col(a) != col(b) );
}

static int shapeOK(box B) { return ( (4 <= B.w) && (4 <= B.h) && (B.w <= 3 * B.h) && (B.h <= 3 * B.w) ); }

static int nearC(box B, kk k, cell p) {
  if (!mem(B, p)) { return 0; }
  int dx = ( k.a ? sub(B.x0 + B.w, p.x + 1) : sub(p.x, B.x0) );
  int dy = ( k.b ? sub(B.y0 + B.h, p.y + 1) : sub(p.y, B.y0) );
  return ( (dx + dy) <= 1 );
}

static const kk CORNERS[4] = { {0, 0}, {1, 0}, {0, 1}, {1, 1} };

static int inv1(box B, cell a, cell b) {
  if (!(shapeOK(B) && compat(B, a, b))) { return 0; }
  for (int i = 0; i < 4; i++) {
    for (int j = 0; j < 4; j++) {
      if ( (i != j) && nearC(B, CORNERS[i], a) && nearC(B, CORNERS[j], b) ) { return 1; }
    }
  }
  return 0;
}

// ---------------------------------------------------------------------------
// Paths

static path *pnew(int n) {
  path *P = (path *)aalloc(sizeof(path) + (size_t)(n > 0 ? n : 1) * sizeof(cell));
  P->n = n;
  P->c = (cell *)(P + 1);
  return P;
}

static path *pone(cell a) { path *P = pnew(1); P->c[0] = a; return P; }

// Concatenation of k paths (none of them NULL).
//
static path *pcat(int k, ...) {
  va_list ap;
  int n = 0;
  va_start(ap, k);
  for (int i = 0; i < k; i++) { n += va_arg(ap, path *)->n; }
  va_end(ap);
  path *P = pnew(n);
  int o = 0;
  va_start(ap, k);
  for (int i = 0; i < k; i++) {
    path *Q = va_arg(ap, path *);
    memcpy(P->c + o, Q->c, (size_t)Q->n * sizeof(cell));
    o += Q->n;
  }
  va_end(ap);
  return P;
}

static path *prev(path *Q) {
  path *P = pnew(Q->n);
  for (int i = 0; i < Q->n; i++) { P->c[i] = Q->c[Q->n - 1 - i]; }
  return P;
}

static path *pslice(path *Q, int i, int j) {
  path *P = pnew(j - i);
  memcpy(P->c, Q->c + i, (size_t)(j - i) * sizeof(cell));
  return P;
}

static path *ptr(path *Q, int ox, int oy) {
  path *P = pnew(Q->n);
  for (int i = 0; i < Q->n; i++) { P->c[i] = C(Q->c[i].x + ox, Q->c[i].y + oy); }
  return P;
}

static path *pswap(path *Q) {
  path *P = pnew(Q->n);
  for (int i = 0; i < Q->n; i++) { P->c[i] = cswap(Q->c[i]); }
  return P;
}

static path *prefl(path *Q, box B) {
  path *P = pnew(Q->n);
  for (int i = 0; i < Q->n; i++) { P->c[i] = crefl(B, Q->c[i]); }
  return P;
}

static path *preflY(path *Q, box B) {
  path *P = pnew(Q->n);
  for (int i = 0; i < Q->n; i++) { P->c[i] = creflY(B, Q->c[i]); }
  return P;
}

// ---------------------------------------------------------------------------
// Move words and checks (Check.lean, CheckB.lean)

static cell mv(cell p, int d) {
  if      (d == 0) { return C(p.x + 1, p.y); }
  else if (d == 1) { return C(sub(p.x, 1), p.y); }
  else if (d == 2) { return C(p.x, p.y + 1); }
  return C(p.x, sub(p.y, 1));
}

// `decode n p m`: the n + 1 cells from p along the word m.
//
static path *decode(int n, cell p, const char *m) {
  path *P = pnew(n + 1);
  int L = (int)strlen(m);
  P->c[0] = p;
  for (int i = 0; i < n; i++) {
    p = mv(p, ( (i < L) ? (m[i] - '0') : 0 ));
    P->c[i + 1] = p;
  }
  return P;
}

static int pathB(path *P, cell a, cell b) {
  if ( (P->n == 0) || !ceq(P->c[0], a) || !ceq(P->c[P->n - 1], b) ) { return 0; }
  for (int i = 0; i + 1 < P->n; i++) { if (!adj(P->c[i], P->c[i + 1])) { return 0; } }
  return 1;
}

// `coverB B J S` for k paths: J holds 2k cells (pairs of ends).
//
static int coverB(box B, int k, const cell *J, path **S) {
  int n = 0;
  for (int i = 0; i < k; i++) {
    if (!pathB(S[i], J[2 * i], J[2 * i + 1])) { return 0; }
    n += S[i]->n;
  }
  if (n != B.w * B.h) { return 0; }
  unsigned char *seen = (unsigned char *)calloc((size_t)(B.w * B.h > 0 ? B.w * B.h : 1), 1);
  int ok = 1;
  for (int i = 0; (i < k) && ok; i++) {
    for (int j = 0; j < S[i]->n; j++) {
      cell p = S[i]->c[j];
      if (!mem(B, p)) { ok = 0; break; }
      int idx = (p.y - B.y0) * B.w + (p.x - B.x0);
      if (seen[idx]) { ok = 0; break; }
      seen[idx] = 1;
    }
  }
  free(seen);
  return ok;
}

static int cover1(box B, cell a, cell b, path *P) {
  cell J[2] = { a, b };
  return coverB(B, 1, J, &P);
}

static int cover2(box B, cell a1, cell b1, cell a2, cell b2, path *P1, path *P2) {
  cell J[4] = { a1, b1, a2, b2 };
  path *S[2] = { P1, P2 };
  return coverB(B, 2, J, S);
}

// ---------------------------------------------------------------------------
// Tables

static const trow *tlook(const trow *rows, int n, int k1, int k2) {
  int lo = 0, hi = n - 1;
  while (lo <= hi) {
    int mid = (lo + hi) / 2;
    const trow *r = rows + mid;
    if ( (r->k1 == k1) && (r->k2 == k2) ) { return r; }
    if ( (r->k1 < k1) || ((r->k1 == k1) && (r->k2 < k2)) ) { lo = mid + 1; }
    else { hi = mid - 1; }
  }
  return NULL;
}

static int key4(cell a, cell b) { return ((a.x * 12 + a.y) * 12 + b.x) * 12 + b.y; }
static int key5(cell a, cell b) { return ((a.x * 32 + a.y) * 32 + b.x) * 32 + b.y; }

// ---------------------------------------------------------------------------
// Corner leaves (Leaf.lean) and corner jobs (Corner.lean)

static int flipK(cell q, cell p) { return ( (col(q) == col(p)) ? 1 : 0 ); }
static cell toO(box B, cell p) { return C(sub(p.x, B.x0), sub(p.y, B.y0)); }

static path *leafPath(box B, cell a, cell b) {
  cell a0 = toO(B, a), b0 = toO(B, b);
  const trow *r = tlook(tab1_rows, tab1_n, B.w * 12 + B.h, key4(a0, b0));
  path *P = decode(sub(B.w * B.h, 1), a0, ( r ? r->w1 : "" ));
  return ptr(P, B.x0, B.y0);
}

static int half(int a) { return a / 2; }
static int cut1(int w, int h) { return ( (((h % 2) == 1) && ((half(w) % 2) == 1)) ? sub(half(w), 1) : half(w) ); }
static int r2a(int w, int h) { return ( (((w % 2) == 1) && ((half(h) % 2) == 1)) ? sub(half(h), 1) : half(h) ); }

static int ok2a(int w, int h) {
  int r = r2a(w, h);
  return ( (4 <= r) && (4 <= sub(h, r)) && (w <= 3 * r) && (w <= 3 * sub(h, r)) );
}

static int cs2b(int w, int h) {
  int m = imin(half(w), 3 * half(h));
  return ( ((m % 2) == 0) ? m : sub(m, 1) );
}

static int r3h(int h) { return ( ((half(h) % 2) == 0) ? half(h) : sub(half(h), 1) ); }

static box lox(box B, int c) { return BX(B.x0, B.y0, c, B.h); }
static box hix(box B, int c) { return BX(B.x0 + c, B.y0, sub(B.w, c), B.h); }
static box loy(box B, int c) { return BX(B.x0, B.y0, B.w, c); }
static box hiy(box B, int c) { return BX(B.x0, B.y0 + c, B.w, sub(B.h, c)); }

static path *solve(int n, box B, cell a, cell b);

static path *sPath(box B, cell a, cell b, int i) {
  int cs = cs2b(B.w, B.h), M = B.h;
  cell A = toO(B, a), Bc = toO(B, b);
  const trow *r = tlook(tab2_rows, tab2_n, cs * 12 + M, key4(A, Bc));
  int n1 = ( r ? r->f[0] : 0 );
  path *P;
  if (i == 0) { P = decode(n1, A, ( r ? r->w1 : "" )); }
  else {
    cell s2 = C(sub(cs, 1), sub(sub(M, 1), flipK(C(sub(cs, 1), sub(M, 1)), Bc)));
    P = decode(sub(sub(cs * M, n1), 2), s2, ( r ? r->w2 : "" ));
  }
  return ptr(P, B.x0, B.y0);
}

static path *case3(int n, box B, cell a, cell b, int trans) {
  int r = r3h(B.h), m = half(B.w);
  int y = sub(B.y0 + r, 1), x2 = sub(B.x0 + B.w, 1);
  cell u1 = C(B.x0 + flipK(C(B.x0, y), a), y);
  cell v1 = C(u1.x, B.y0 + r);
  cell u2 = C(sub(x2, flipK(C(x2, y), b)), y);
  cell v2 = C(u2.x, B.y0 + r);
  box B1 = lox(loy(B, r), m), B2 = hiy(B, r), B3 = hix(loy(B, r), m);
  if (trans) {
    return pcat(3, solve(n, boxT(B1), cswap(a), cswap(u1)),
                   solve(n, boxT(B2), cswap(v1), cswap(v2)),
                   solve(n, boxT(B3), cswap(u2), cswap(b)));
  }
  return pcat(3, solve(n, B1, a, u1), solve(n, B2, v1, v2), solve(n, B3, u2, b));
}

static path *stepB(int n, box B, cell a, cell b) {
  if ( (a.y <= B.y0 + 1) && (b.y <= B.y0 + 1) && (2 * B.w <= 3 * B.h) ) {
    return case3(n, B, a, b, 0);
  }
  int c = cut1(B.w, B.h);
  int x = sub(B.x0 + c, 1);
  cell u = C(x, B.y0 + flipK(C(x, B.y0), a));
  cell v = C(B.x0 + c, u.y);
  return pcat(2, solve(n, lox(B, c), a, u), solve(n, hix(B, c), v, b));
}

static path *stepF(int n, box B, cell a, cell b) {
  if (b.x <= B.x0 + 1) {
    if (2 * B.w <= 3 * B.h) { return case3(n, boxT(B), cswap(a), cswap(b), 1); }
    if (ok2a(B.w, B.h)) {
      int r = r2a(B.w, B.h);
      int y = sub(B.y0 + r, 1);
      cell u = C(sub(sub(B.x0 + B.w, 1), flipK(C(sub(B.x0 + B.w, 1), y), a)), y);
      cell v = C(u.x, B.y0 + r);
      return pcat(2, solve(n, loy(B, r), a, u), solve(n, hiy(B, r), v, b));
    }
    int cs = cs2b(B.w, B.h);
    int x = sub(B.x0 + cs, 1);
    cell s1 = C(x, B.y0 + flipK(C(x, B.y0), a));
    cell r1 = C(B.x0 + cs, s1.y);
    cell s2 = C(x, sub(sub(B.y0 + B.h, 1), flipK(C(x, sub(B.y0 + B.h, 1)), b)));
    cell r2 = C(B.x0 + cs, s2.y);
    if ( (cs <= 11) && (B.h <= 11) ) {
      return pcat(3, sPath(B, a, b, 0), solve(n, hix(B, cs), r1, r2), sPath(B, a, b, 1));
    }
    return pcat(3, solve(n, loy(lox(B, cs), half(B.h)), a, s1), solve(n, hix(B, cs), r1, r2),
                solve(n, hiy(lox(B, cs), half(B.h)), s2, b));
  }
  if ( (B.y0 + B.h <= a.y + 2) && (B.y0 + B.h <= b.y + 2) ) {
    return preflY(stepB(n, B, creflY(B, a), creflY(B, b)), B);
  }
  return stepB(n, B, a, b);
}

static int first(box B, cell a, cell b) { return ( (a.x <= B.x0 + 1) && (!(b.x <= B.x0 + 1) || (a.y <= B.y0 + 1)) ); }

static path *stepS(int n, box B, cell a, cell b) {
  return ( first(B, a, b) ? stepF(n, B, a, b) : prev(stepF(n, B, b, a)) );
}

static path *core(int n, box B, cell a, cell b) {
  if (B.w <= 11) { return leafPath(B, a, b); }
  if ( (B.x0 + 1 < a.x) && (B.x0 + 1 < b.x) ) { return prefl(stepS(n, B, crefl(B, a), crefl(B, b)), B); }
  return stepS(n, B, a, b);
}

// `solve n` of Corner.lean; the `go` of `core` is `solve (n - 1)`.
//
static path *solve(int n, box B, cell a, cell b) {
  if (n == 0) { return pone(a); }
  if (B.h <= B.w) { return core(n - 1, B, a, b); }
  return pswap(core(n - 1, boxT(B), cswap(a), cswap(b)));
}

static path *stPath(box B, cell a, cell b) { return solve(B.w + B.h, B, a, b); }

// ---------------------------------------------------------------------------
// Frames (One.lean)

static cell ffr(box B, kk k, int sw, cell p) {
  int x = ( k.a ? sub(B.x0 + B.w, p.x + 1) : sub(p.x, B.x0) );
  int y = ( k.b ? sub(B.y0 + B.h, p.y + 1) : sub(p.y, B.y0) );
  return ( sw ? C(y, x) : C(x, y) );
}

static cell fto(box B, kk k, int sw, cell q) {
  int x = ( sw ? q.y : q.x );
  int y = ( sw ? q.x : q.y );
  return C(( k.a ? sub(B.x0 + B.w, x + 1) : B.x0 + x ), ( k.b ? sub(B.y0 + B.h, y + 1) : B.y0 + y ));
}

static path *pfto(path *Q, box B, kk k, int sw) {
  path *P = pnew(Q->n);
  for (int i = 0; i < Q->n; i++) { P->c[i] = fto(B, k, sw, Q->c[i]); }
  return P;
}

static path *pffr(path *Q, box B, kk k, int sw) {
  path *P = pnew(Q->n);
  for (int i = 0; i < Q->n; i++) { P->c[i] = ffr(B, k, sw, Q->c[i]); }
  return P;
}

static int fU(box B, int sw) { return ( sw ? B.h : B.w ); }
static int fV(box B, int sw) { return ( sw ? B.w : B.h ); }

static int nearK(box B, cell p, kk *k) {
  for (int i = 0; i < 4; i++) { if (nearC(B, CORNERS[i], p)) { *k = CORNERS[i]; return 1; } }
  return 0;
}

static path *cGo(box B, cell a, cell b) { return ( inv1(B, a, b) ? stPath(B, a, b) : NULL ); }

static int midOK(int L, int c) { return ( (4 <= c) && (c + 4 <= L) && (L <= 3 * c) && (3 * c <= 2 * L) ); }
static int halfOK(int L, int c) { return ( (4 <= c) && (c + 4 <= L) && (L <= 4 * c) && (4 * c <= 3 * L) ); }

// `cutsM L` (`midROrd L`): positions in the middle third, nearest the middle first.
//
static int cutsM(int L, int *out) {
  int n = 0;
  for (int d = 0; d <= L; d++) {
    int cs[2] = { sub(half(L), d), half(L) + d + 1 };
    for (int i = 0; i < 2; i++) { if (midOK(L, cs[i])) { out[n++] = cs[i]; } }
  }
  return n;
}

static int halfROrd(int L, int *out) {
  int n = 0;
  for (int d = 0; d <= L; d++) {
    int cs[2] = { sub(half(L), d), half(L) + d + 1 };
    for (int i = 0; i < 2; i++) { if (halfOK(L, cs[i])) { out[n++] = cs[i]; } }
  }
  return n;
}

static int midREvenOrd(int L, int *out) {
  amark_t mk = amark();
  int *tmp = (int *)aalloc(sizeof(int) * (size_t)(2 * L + 4));
  int m = cutsM(L, tmp), n = 0;
  for (int i = 0; i < m; i++) { if ((tmp[i] % 2) == 0) { out[n++] = tmp[i]; } }
  for (int i = 0; i < m; i++) { if ((tmp[i] % 2) == 1) { out[n++] = tmp[i]; } }
  arelease(mk);
  return n;
}
static cell pickC(cell a, cell b, int k) { return ( (col(a) == k) ? a : b ); }
static int sLeaf(int U, int V) { return ( (imax(U, V) <= 7) || ((imax(U, V) <= 9) && (imin(U, V) <= 7)) ); }
static int zLeaf(int U, int V) { return ( (imax(U, V) <= 7) || ((imin(U, V) <= 7) && (imax(U, V) <= 8)) ); }

static zres *zr(path *p1, path *p2, int t) {
  zres *z = (zres *)aalloc(sizeof(zres));
  z->p1 = p1; z->p2 = p2; z->t = t;
  return z;
}

// ---------------------------------------------------------------------------
// Leaves of one-interior and two-path jobs (General.lean, One.lean)

static zres *zLeafT(int opp, int w, int h, cell pi, cell x, cell p1, cell p2) {
  const trow *e = ( opp ? tlook(tabZo_rows, tabZo_n, w * 32 + h, key5(pi, x)) : tlook(tabZs_rows, tabZs_n, w * 32 + h, key5(pi, x)) );
  if (e == NULL) { return NULL; }
  int bit = e->f[0], t = e->f[1], n1 = e->f[2];
  int c1 = ( (col(x) == col(pi)) ? 1 - col(pi) : bit );
  int c2 = ( (col(x) == col(pi)) ? 1 - col(pi) : sub(1, bit) );
  cell q1 = pickC(C(sub(w, 1), 0), C(sub(w, 1), 1), c1);
  cell q2 = ( opp ? pickC(C(0, sub(h, 1)), C(1, sub(h, 1)), c2) : pickC(C(sub(w, 1), sub(h, 1)), C(sub(w, 1), sub(h, 2)), c2) );
  if (!(ceq(q1, p1) && ceq(q2, p2))) { return NULL; }
  path *P1 = decode(n1, pi, e->w1);
  path *P2 = decode(sub(sub(w * h, n1), 2), ( t ? p1 : p2 ), e->w2);
  if (!cover2(boxO(w, h), pi, ( t ? p2 : p1 ), ( t ? p1 : p2 ), x, P1, P2)) { return NULL; }
  return zr(P1, P2, t);
}

static const char *look5(int w, int h, cell a, cell b) {
  const trow *r = tlook(tabG_rows, tabG_n, w * 32 + h, key5(a, b));
  if (r) { return r->w1; }
  r = tlook(tabT_rows, tabT_n, w * 32 + h, key5(a, b));
  return ( r ? r->w1 : NULL );
}

static path *leafRel(int w, int h, cell a, cell b) {
  if (a.y * w + a.x < b.y * w + b.x) {
    const char *m = look5(w, h, a, b);
    return ( m ? decode(sub(w * h, 1), a, m) : NULL );
  }
  const char *m = look5(w, h, b, a);
  return ( m ? prev(decode(sub(w * h, 1), b, m)) : NULL );
}

static path *leafG(box B, cell a, cell b) {
  path *P;
  if (B.h <= B.w) {
    path *Q = leafRel(B.w, B.h, toO(B, a), toO(B, b));
    if (Q == NULL) { return NULL; }
    P = ptr(Q, B.x0, B.y0);
  }
  else {
    path *Q = leafRel(B.h, B.w, cswap(toO(B, a)), cswap(toO(B, b)));
    if (Q == NULL) { return NULL; }
    P = pnew(Q->n);
    for (int i = 0; i < Q->n; i++) { P->c[i] = C(Q->c[i].y + B.x0, Q->c[i].x + B.y0); }
  }
  return ( cover1(B, a, b, P) ? P : NULL );
}

// ---------------------------------------------------------------------------
// One-interior jobs (One.lean)

enum { S_SEP, S_ZOOM, S_LSPLIT, S_UTURN };
typedef struct { int k, c, r, a, b; } sstep;

static int sValid(int U, int V, cell pi, cell x, sstep s) {
  int c = s.c, r = s.r;
  switch (s.k) {
    case S_SEP: {
      int j = s.r;
      return ( (c <= x.x) && shapeOK(BX(0, 0, c, V)) && shapeOK(BX(c, 0, sub(U, c), V)) && !ceq(C(c, j), x) &&
               compat(BX(0, 0, c, V), pi, C(sub(c, 1), j)) && compat(BX(c, 0, sub(U, c), V), C(c, j), x) );
    }
    case S_ZOOM:
      return ( (x.x < c) && (x.y < r) && shapeOK(BX(0, 0, c, r)) && shapeOK(BX(c, 0, sub(U, c), V)) &&
               shapeOK(BX(0, r, c, sub(V, r))) && evenB(BX(0, 0, c, r)) &&
               (!evenB(boxO(U, V)) || (evenB(BX(c, 0, sub(U, c), V)) && evenB(BX(0, r, c, sub(V, r))))) &&
               !ceq(x, C(sub(c, 1), 0)) && !ceq(x, C(sub(c, 1), 1)) && !ceq(x, C(0, sub(r, 1))) && !ceq(x, C(1, sub(r, 1))) );
    case S_LSPLIT: {
      int yb = sub(sub(V, 1), s.b);
      return ( (x.x < c) && (r <= x.y) && shapeOK(BX(0, 0, c, r)) && shapeOK(BX(c, 0, sub(U, c), V)) &&
               shapeOK(BX(0, r, c, sub(V, r))) && !ceq(C(sub(c, 1), yb), x) &&
               compat(BX(0, 0, c, r), pi, C(sub(c, 1), s.a)) && compat(BX(c, 0, sub(U, c), V), C(c, s.a), C(c, yb)) &&
               compat(BX(0, r, c, sub(V, r)), C(sub(c, 1), yb), x) );
    }
    default:
      return ( (x.x < c) && zLeaf(c, V) && shapeOK(BX(0, 0, c, V)) && shapeOK(BX(c, 0, sub(U, c), V)) &&
               evenB(BX(0, 0, c, V)) && (!evenB(boxO(U, V)) || evenB(BX(c, 0, sub(U, c), V))) &&
               !ceq(x, C(sub(c, 1), 0)) && !ceq(x, C(sub(c, 1), 1)) && !ceq(x, C(sub(c, 1), sub(V, 1))) &&
               !ceq(x, C(sub(c, 1), sub(V, 2))) );
  }
}

// Validity in the frame (o = 0) or its transpose (o = 1).
//
static int sValidO(int U, int V, cell pi, cell x, int o, sstep s) {
  return ( o ? sValid(V, U, cswap(pi), cswap(x), s) : sValid(U, V, pi, x, s) );
}

// `sPlan`: the first valid candidate of `sCandsOrd`.
//
static int sPlan(int U, int V, cell pi, cell x, int *po, sstep *ps) {
  static const int ord0[10][2] = { {2,0}, {2,1}, {0,1}, {0,0}, {1,1}, {1,0}, {3,0}, {3,1}, {4,0}, {4,1} };
  static const int ord1[10][2] = { {2,1}, {2,0}, {0,0}, {0,1}, {1,0}, {1,1}, {3,0}, {3,1}, {4,0}, {4,1} };
  static const int ord2[10][2] = { {0,1}, {0,0}, {1,1}, {1,0}, {2,1}, {2,0}, {3,1}, {3,0}, {4,1}, {4,0} };
  static const int ord3[10][2] = { {0,0}, {0,1}, {1,0}, {1,1}, {2,0}, {2,1}, {3,0}, {3,1}, {4,0}, {4,1} };
  const int (*ord)[2];
  if (2 * imax(U, V) <= 3 * imin(U, V)) { ord = ( (U < V) ? ord0 : ord1 ); }
  else { ord = ( (U < V) ? ord2 : ord3 ); }
  amark_t mk = amark();
  int mx = imax(U, V);
  int *ca = (int *)aalloc(sizeof(int) * (size_t)(2 * mx + 4));
  int *cb = (int *)aalloc(sizeof(int) * (size_t)(2 * mx + 4));
  int found = 0;
  for (int g = 0; (g < 10) && !found; g++) {
    int kind = ord[g][0], o = ord[g][1];
    int A = ( o ? V : U ), Bd = ( o ? U : V );
    if ( (kind == 0) || (kind == 4) ) {
      int na_ = ( (kind == 0) ? cutsM(A, ca) : halfROrd(A, ca) );
      int js[4] = { 0, 1, sub(Bd, 1), sub(Bd, 2) };
      for (int ic = 0; (ic < na_) && !found; ic++) {
        for (int i = 0; i < 4; i++) {
          sstep s = { S_SEP, ca[ic], js[i], 0, 0 };
          if (sValidO(U, V, pi, x, o, s)) { *po = o; *ps = s; found = 1; break; }
        }
      }
    }
    else if (kind == 1) {
      int na_ = cutsM(A, ca), nb_ = cutsM(Bd, cb);
      for (int ic = 0; (ic < na_) && !found; ic++) {
        for (int ir = 0; ir < nb_; ir++) {
          sstep s = { S_ZOOM, ca[ic], cb[ir], 0, 0 };
          if (sValidO(U, V, pi, x, o, s)) { *po = o; *ps = s; found = 1; break; }
        }
      }
    }
    else if (kind == 2) {
      int na_ = midREvenOrd(A, ca), nb_ = cutsM(Bd, cb);
      for (int ic = 0; (ic < na_) && !found; ic++) {
        for (int ir = 0; (ir < nb_) && !found; ir++) {
          for (int ab = 0; ab < 4; ab++) {
            sstep s = { S_LSPLIT, ca[ic], cb[ir], ab / 2, ab % 2 };
            if (sValidO(U, V, pi, x, o, s)) { *po = o; *ps = s; found = 1; break; }
          }
        }
      }
    }
    else {
      for (int c = 4; c <= A; c++) {
        sstep s = { S_UTURN, c, 0, 0, 0 };
        if (sValidO(U, V, pi, x, o, s)) { *po = o; *ps = s; found = 1; break; }
      }
    }
  }
  arelease(mk);
  return found;
}

static path *sGo(int n, box B, cell pi, cell x);
static zres *zGo(int n, box Q, cell pi, cell x, cell e1, cell e2);

static cell zbG1(int c, int a) { return pickC(C(c, 0), C(c, 1), a); }
static cell zbG2(int U, int V, int c, int a) { return pickC(C(c, sub(V, 1)), C(c, sub(V, 2)), ( evenB(BX(c, 0, sub(U, c), V)) ? 1 - a : a )); }

static cell zbH2(int U, int V, int c, int r, int a) {
  int q = col(C(sub(c, 1), zbG2(U, V, c, a).y));
  return pickC(C(0, r), C(1, r), ( evenB(BX(0, r, c, sub(V, r))) ? 1 - q : q ));
}

static path *sZoomBit(int n, int U, int V, cell pi, cell x, int c, int r, int a) {
  cell g1 = zbG1(c, a), g2 = zbG2(U, V, c, a), h2 = zbH2(U, V, c, r, a);
  path *PR = cGo(BX(c, 0, sub(U, c), V), g1, g2);
  if (PR == NULL) { return NULL; }
  path *PT = cGo(BX(0, r, c, sub(V, r)), C(sub(c, 1), g2.y), h2);
  if (PT == NULL) { return NULL; }
  zres *z = zGo(n, BX(0, 0, c, r), pi, x, C(sub(c, 1), g1.y), C(h2.x, sub(r, 1)));
  if (z == NULL) { return NULL; }
  return ( z->t ? pcat(4, z->p1, prev(PT), prev(PR), z->p2) : pcat(4, z->p1, PR, PT, z->p2) );
}

static path *sUturnBit(int U, int V, cell pi, cell x, int c, int a) {
  cell g1 = zbG1(c, a), g2 = zbG2(U, V, c, a);
  path *PR = cGo(BX(c, 0, sub(U, c), V), g1, g2);
  if (PR == NULL) { return NULL; }
  zres *z = zLeafT(0, c, V, pi, x, C(sub(c, 1), g1.y), C(sub(c, 1), g2.y));
  if (z == NULL) { return NULL; }
  return ( z->t ? pcat(3, z->p1, prev(PR), z->p2) : pcat(3, z->p1, PR, z->p2) );
}

static path *sRun(int n, int U, int V, cell pi, cell x, sstep s) {
  int c = s.c, r = s.r;
  switch (s.k) {
    case S_SEP: {
      int j = s.r;
      path *P = cGo(BX(0, 0, c, V), pi, C(sub(c, 1), j));
      if (P == NULL) { return NULL; }
      path *Q = sGo(n, BX(c, 0, sub(U, c), V), C(c, j), x);
      return ( Q ? pcat(2, P, Q) : NULL );
    }
    case S_ZOOM: {
      amark_t m = amark();
      path *P = sZoomBit(n, U, V, pi, x, c, r, 0);
      if (P) { return P; }
      arelease(m);
      return sZoomBit(n, U, V, pi, x, c, r, 1);
    }
    case S_LSPLIT: {
      int yb = sub(sub(V, 1), s.b);
      path *P1 = cGo(BX(0, 0, c, r), pi, C(sub(c, 1), s.a));
      if (P1 == NULL) { return NULL; }
      path *P2 = cGo(BX(c, 0, sub(U, c), V), C(c, s.a), C(c, yb));
      if (P2 == NULL) { return NULL; }
      path *P3 = sGo(n, BX(0, r, c, sub(V, r)), C(sub(c, 1), yb), x);
      return ( P3 ? pcat(3, P1, P2, P3) : NULL );
    }
    default: {
      amark_t m = amark();
      path *P = sUturnBit(U, V, pi, x, c, 0);
      if (P) { return P; }
      arelease(m);
      return sUturnBit(U, V, pi, x, c, 1);
    }
  }
}

static path *sCan(int n, int U, int V, cell pi, cell x) {
  if (sLeaf(U, V)) { return leafG(boxO(U, V), pi, x); }
  int o = 0;
  sstep s = { 0, 0, 0, 0, 0 };
  if (!sPlan(U, V, pi, x, &o, &s)) { return NULL; }
  if (!o) { return sRun(n, U, V, pi, x, s); }
  path *P = sRun(n, V, U, cswap(pi), cswap(x), s);
  return ( P ? pswap(P) : NULL );
}

// `sGo n` with `sStep (sGo (n - 1)) (zGo (n - 1))`.
//
static path *sGo(int n, box B, cell pi, cell x) {
  if (n == 0) { return NULL; }
  if (!mem(B, x)) { return NULL; }
  if (inv1(B, pi, x)) { return stPath(B, pi, x); }
  kk k;
  if (!nearK(B, pi, &k)) { return NULL; }
  path *P = sCan(n - 1, B.w, B.h, ffr(B, k, 0, pi), ffr(B, k, 0, x));
  return ( P ? pfto(P, B, k, 0) : NULL );
}

enum { Z_HSPLIT, Z_VSPLIT, Z_ZOOM, Z_VPEEL, Z_HPEEL };

static int zWide(int U, int V) { return ( (3 * V < 2 * U) || (V < 8) ); }

static int zValid(int U, int V, cell x, int k, int c, int r) {
  switch (k) {
    case Z_HSPLIT:
      return ( !zWide(U, V) && (r <= x.y) && evenB(BX(0, 0, U, r)) && shapeOK(BX(0, 0, U, r)) && shapeOK(BX(0, r, U, sub(V, r))) );
    case Z_VSPLIT:
      return ( (c <= x.x) && evenB(BX(0, 0, c, V)) && shapeOK(BX(0, 0, c, V)) && shapeOK(BX(c, 0, sub(U, c), V)) );
    case Z_ZOOM:
      return ( !zWide(U, V) && (x.x < c) && (x.y < r) && shapeOK(BX(0, 0, c, r)) &&
               shapeOK(BX(c, 0, sub(U, c), V)) && shapeOK(BX(0, r, c, sub(V, r))) && evenB(BX(0, 0, c, r)) &&
               evenB(BX(c, 0, sub(U, c), V)) && evenB(BX(0, r, c, sub(V, r))) &&
               !ceq(x, C(sub(c, 1), 0)) && !ceq(x, C(sub(c, 1), 1)) && !ceq(x, C(0, sub(r, 1))) && !ceq(x, C(1, sub(r, 1))) );
    case Z_VPEEL:
      return ( (x.x < c) && shapeOK(BX(0, 0, c, V)) && shapeOK(BX(c, 0, sub(U, c), V)) &&
               evenB(BX(0, 0, c, V)) && evenB(BX(c, 0, sub(U, c), V)) && !ceq(x, C(sub(c, 1), 0)) && !ceq(x, C(sub(c, 1), 1)) );
    default:
      return ( !zWide(U, V) && (x.y < r) && shapeOK(BX(0, 0, U, r)) && shapeOK(BX(0, r, U, sub(V, r))) &&
               evenB(BX(0, 0, U, r)) && evenB(BX(0, r, U, sub(V, r))) && !ceq(x, C(0, sub(r, 1))) && !ceq(x, C(1, sub(r, 1))) );
  }
}

static int zPlan(int U, int V, cell x, int *pk, int *pc, int *pr) {
  amark_t mk = amark();
  int *cu = (int *)aalloc(sizeof(int) * (size_t)(2 * U + 4)), *cv = (int *)aalloc(sizeof(int) * (size_t)(2 * V + 4));
  int nu = cutsM(U, cu), nv = cutsM(V, cv), found = 0;
  for (int i = 0; (i < nv) && !found; i++) {
    if (zValid(U, V, x, Z_HSPLIT, 0, cv[i])) { *pk = Z_HSPLIT; *pc = 0; *pr = cv[i]; found = 1; }
  }
  for (int i = 0; (i < nu) && !found; i++) {
    if (zValid(U, V, x, Z_VSPLIT, cu[i], 0)) { *pk = Z_VSPLIT; *pc = cu[i]; *pr = 0; found = 1; }
  }
  for (int i = 0; (i < nu) && !found; i++) {
    for (int j = 0; (j < nv) && !found; j++) {
      if (zValid(U, V, x, Z_ZOOM, cu[i], cv[j])) { *pk = Z_ZOOM; *pc = cu[i]; *pr = cv[j]; found = 1; }
    }
  }
  for (int i = 0; (i < nu) && !found; i++) {
    if (zValid(U, V, x, Z_VPEEL, cu[i], 0)) { *pk = Z_VPEEL; *pc = cu[i]; *pr = 0; found = 1; }
  }
  for (int i = 0; (i < nv) && !found; i++) {
    if (zValid(U, V, x, Z_HPEEL, 0, cv[i])) { *pk = Z_HPEEL; *pc = 0; *pr = cv[i]; found = 1; }
  }
  arelease(mk);
  return found;
}

static zres *zRun(int n, int U, int V, cell pi, cell x, cell E1, cell E2, int k, int c, int r) {
  switch (k) {
    case Z_HSPLIT: {
      path *A = cGo(BX(0, 0, U, r), pi, E1);
      if (A == NULL) { return NULL; }
      path *P = sGo(n, BX(0, r, U, sub(V, r)), E2, x);
      return ( P ? zr(A, P, 0) : NULL );
    }
    case Z_VSPLIT: {
      path *A = cGo(BX(0, 0, c, V), pi, E2);
      if (A == NULL) { return NULL; }
      path *P = sGo(n, BX(c, 0, sub(U, c), V), E1, x);
      return ( P ? zr(A, P, 1) : NULL );
    }
    case Z_ZOOM: {
      cell f1 = pickC(C(sub(c, 1), 0), C(sub(c, 1), 1), col(E1));
      cell f2 = pickC(C(0, sub(r, 1)), C(1, sub(r, 1)), col(E2));
      path *PR = cGo(BX(c, 0, sub(U, c), V), C(c, f1.y), E1);
      if (PR == NULL) { return NULL; }
      path *PT = cGo(BX(0, r, c, sub(V, r)), E2, C(f2.x, r));
      if (PT == NULL) { return NULL; }
      zres *z = zGo(n, BX(0, 0, c, r), pi, x, f1, f2);
      if (z == NULL) { return NULL; }
      return ( z->t ? zr(pcat(2, z->p1, prev(PT)), pcat(2, prev(PR), z->p2), 1) : zr(pcat(2, z->p1, PR), pcat(2, PT, z->p2), 0) );
    }
    case Z_VPEEL: {
      cell f1 = pickC(C(sub(c, 1), 0), C(sub(c, 1), 1), col(E1));
      path *PR = cGo(BX(c, 0, sub(U, c), V), C(c, f1.y), E1);
      if (PR == NULL) { return NULL; }
      zres *z = zGo(n, BX(0, 0, c, V), pi, x, f1, E2);
      if (z == NULL) { return NULL; }
      return ( z->t ? zr(z->p1, pcat(2, prev(PR), z->p2), 1) : zr(pcat(2, z->p1, PR), z->p2, 0) );
    }
    default: {
      cell f2 = pickC(C(0, sub(r, 1)), C(1, sub(r, 1)), col(E2));
      path *PT = cGo(BX(0, r, U, sub(V, r)), E2, C(f2.x, r));
      if (PT == NULL) { return NULL; }
      zres *z = zGo(n, BX(0, 0, U, r), pi, x, E1, f2);
      if (z == NULL) { return NULL; }
      return ( z->t ? zr(pcat(2, z->p1, prev(PT)), z->p2, 1) : zr(z->p1, pcat(2, PT, z->p2), 0) );
    }
  }
}

static zres *zCan(int n, int U, int V, cell pi, cell x, cell E1, cell E2) {
  if (zLeaf(U, V)) { return zLeafT(1, U, V, pi, x, E1, E2); }
  int k = 0, c = 0, r = 0;
  if (!zPlan(U, V, x, &k, &c, &r)) { return NULL; }
  return zRun(n, U, V, pi, x, E1, E2, k, c, r);
}

// `zGo n` with `zStep (sGo (n - 1)) (zGo (n - 1))`.
//
static zres *zGo(int n, box Q, cell pi, cell x, cell e1, cell e2) {
  if (n == 0) { return NULL; }
  if (!(mem(Q, x) && mem(Q, e1) && mem(Q, e2))) { return NULL; }
  kk k;
  if (!nearK(Q, pi, &k)) { return NULL; }
  int sw = ( Q.w < Q.h );
  int U = fU(Q, sw), V = fV(Q, sw);
  cell a = ffr(Q, k, sw, e1), b = ffr(Q, k, sw, e2);
  cell pi1 = ffr(Q, k, sw, pi), x1 = ffr(Q, k, sw, x);
  zres *z;
  if ( (a.x + 1 == U) && (a.y <= 1) && (b.y + 1 == V) && (b.x <= 1) ) {
    z = zCan(n - 1, U, V, pi1, x1, a, b);
    return ( z ? zr(pfto(z->p1, Q, k, sw), pfto(z->p2, Q, k, sw), z->t) : NULL );
  }
  if ( (b.x + 1 == U) && (b.y <= 1) && (a.y + 1 == V) && (a.x <= 1) ) {
    z = zCan(n - 1, U, V, pi1, x1, b, a);
    return ( z ? zr(pfto(z->p1, Q, k, sw), pfto(z->p2, Q, k, sw), !z->t) : NULL );
  }
  return NULL;
}

static path *onePath(box B, cell pi, cell x) { return sGo(B.w + B.h, B, pi, x); }

// ---------------------------------------------------------------------------
// Two-path jobs (Two.lean)

static cell wB1(int lp, int V) { return ( lp ? C(0, sub(V, 2)) : C(1, sub(V, 1)) ); }
static int trapAt(cell c, cell s, cell t) { return ( adj(s, c) && adj(t, c) ); }

static int inS4(cell p) { return ( ceq(p, C(1, 0)) || ceq(p, C(0, 1)) || ceq(p, C(2, 1)) || ceq(p, C(1, 2)) ); }
static int wInf(int lp, int U, int V, cell s, cell t) { return ( !lp && (U == 4) && (V == 4) && inS4(s) && inS4(t) ); }

enum { W_SEPX, W_SEPY, W_PEELX, W_PEELY };

static int wValid(int lp, int U, int V, cell s, cell t, int k, int c) {
  switch (k) {
    case W_SEPX: {
      int lo = ( s.x < c );
      cell e1 = ( lo ? s : t ), e2 = ( lo ? t : s );
      return ( (lo == (c <= t.x)) && shapeOK(BX(0, 0, c, V)) && shapeOK(BX(c, 0, sub(U, c), V)) &&
               (evenB(BX(0, 0, c, V)) || (col(e1) == 0)) && (evenB(BX(c, 0, sub(U, c), V)) || (col(e2) == c % 2)) );
    }
    case W_SEPY: {
      int r = c, lo = ( s.y < r );
      cell e1 = ( lo ? s : t ), e2 = ( lo ? t : s );
      return ( (lo == (r <= t.y)) && shapeOK(BX(0, 0, U, r)) && shapeOK(BX(0, r, U, sub(V, r))) &&
               (evenB(BX(0, 0, U, r)) || (col(e1) == 0)) && (evenB(BX(0, r, U, sub(V, r))) || (col(e2) == r % 2)) );
    }
    case W_PEELX: {
      if (!( ((c <= s.x) == (c <= t.x)) && shapeOK(BX(0, 0, c, V)) && shapeOK(BX(c, 0, sub(U, c), V)) &&
             evenB(BX(0, 0, c, V)) && evenB(BX(c, 0, sub(U, c), V)) )) { return 0; }
      if (c <= s.x) {
        cell p1 = C(c, sub(V, 1)), p2 = C(c, sub(V, 2));
        return ( !ceq(s, p1) && !ceq(s, p2) && !ceq(t, p1) && !ceq(t, p2) && !trapAt(C(c, 0), s, t) );
      }
      cell p1 = C(sub(c, 1), 0), p2 = C(sub(c, 1), 1);
      return ( !ceq(s, p1) && !ceq(s, p2) && !ceq(t, p1) && !ceq(t, p2) && !trapAt(C(sub(c, 1), sub(V, 1)), s, t) &&
               !wInf(lp, c, V, s, t) );
    }
    default: {
      int r = c;
      if (!( ((r <= s.y) == (r <= t.y)) && shapeOK(BX(0, 0, U, r)) && shapeOK(BX(0, r, U, sub(V, r))) &&
             evenB(BX(0, 0, U, r)) && evenB(BX(0, r, U, sub(V, r))) )) { return 0; }
      if (r <= s.y) {
        cell p1 = C(sub(U, 1), r), p2 = C(sub(U, 2), r);
        return ( !ceq(s, p1) && !ceq(s, p2) && !ceq(t, p1) && !ceq(t, p2) && !trapAt(C(0, r), s, t) &&
                 ( !lp || !wInf(0, U, sub(V, r), C(sub(sub(U, 1), s.x), sub(sub(V, 1), s.y)),
                                                 C(sub(sub(U, 1), t.x), sub(sub(V, 1), t.y))) ) );
      }
      cell p1 = C(0, sub(r, 1)), p2 = C(1, sub(r, 1));
      return ( !ceq(s, p1) && !ceq(s, p2) && !ceq(t, p1) && !ceq(t, p2) && !trapAt(C(sub(U, 1), sub(r, 1)), s, t) &&
               !wInf(0, U, r, s, t) );
    }
  }
}

static int wYFirst(int U, int V, cell s, cell t) {
  return ( (3 * V > 4 * U) ||
           ((3 * U <= 4 * V) && ((sub(s.y, t.y) + sub(t.y, s.y)) > (sub(s.x, t.x) + sub(t.x, s.x)))) );
}

static int wPlan(int lp, int U, int V, cell s, cell t, int *pk, int *pc) {
  amark_t mk = amark();
  int *cu = (int *)aalloc(sizeof(int) * (size_t)(2 * U + 4)), *cv = (int *)aalloc(sizeof(int) * (size_t)(2 * V + 4));
  int nu = cutsM(U, cu), nv = cutsM(V, cv), found = 0;
  int ord[4];
  if (wYFirst(U, V, s, t)) { ord[0] = W_SEPY; ord[1] = W_SEPX; ord[2] = W_PEELY; ord[3] = W_PEELX; }
  else                     { ord[0] = W_SEPX; ord[1] = W_SEPY; ord[2] = W_PEELX; ord[3] = W_PEELY; }
  for (int g = 0; (g < 4) && !found; g++) {
    int k = ord[g];
    int *cs = ( ((k == W_SEPX) || (k == W_PEELX)) ? cu : cv );
    int nc  = ( ((k == W_SEPX) || (k == W_PEELX)) ? nu : nv );
    for (int i = 0; i < nc; i++) {
      if (wValid(lp, U, V, s, t, k, cs[i])) { *pk = k; *pc = cs[i]; found = 1; break; }
    }
  }
  arelease(mk);
  return found;
}

static int wSmall(int U, int V) { return ( (imin(U, V) <= 9) && (imax(U, V) <= 27) ); }

// `wTab1`: the stored row for the ends a, b, checked by `coverB`.
//
static zres *wTab1(int lp, int U, int V, cell a, cell b, cell pa, cell pb) {
  const trow *e = tlook(tabW_rows, tabW_n, ( lp ? 4096 : 0 ) + U * 64 + V, key5(a, b));
  if (e == NULL) { return NULL; }
  int flag = e->f[2], n1 = e->f[3];
  path *P1 = decode(n1, a, e->w1);
  path *P2 = decode(sub(sub(U * V, n1), 2), ( flag ? pa : pb ), e->w2);
  if (!cover2(boxO(U, V), a, ( flag ? pb : pa ), ( flag ? pa : pb ), b, P1, P2)) { return NULL; }
  return zr(P1, P2, flag);
}

static zres *wTabT(int lp, int U, int V, cell s, cell t, cell pa, cell pb) {
  if (key5(t, s) < key5(s, t)) {
    zres *z = wTab1(lp, U, V, t, s, pa, pb);
    return ( z ? zr(prev(z->p2), prev(z->p1), !z->t) : NULL );
  }
  return wTab1(lp, U, V, s, t, pa, pb);
}

static int wGuard(int lp, int U, int V, cell s, cell t, cell pa, cell pb) {
  return ( mem(boxO(U, V), s) && mem(boxO(U, V), t) && (ceq(pa, C(sub(U, 1), 0)) || ceq(pa, C(sub(U, 1), 1))) &&
           (ceq(pb, C(0, sub(V, 1))) || ceq(pb, wB1(lp, V))) );
}

static path *oneJob(box B, cell p, cell e, int toP) {
  if (!compat(B, p, e)) { return NULL; }
  path *P = onePath(B, p, e);
  if (P == NULL) { return NULL; }
  return ( toP ? prev(P) : P );
}

static zres *wGo(int n, int lp, int U, int V, cell s, cell t, cell pa, cell pb);

static zres *wRun(int n, int lp, int U, int V, cell s, cell t, cell pa, cell pb, int k, int c) {
  switch (k) {
    case W_SEPX: {
      if (s.x < c) {
        path *P1 = oneJob(BX(0, 0, c, V), pb, s, 1);
        if (P1 == NULL) { return NULL; }
        path *P2 = oneJob(BX(c, 0, sub(U, c), V), pa, t, 0);
        return ( P2 ? zr(P1, P2, 1) : NULL );
      }
      path *P1 = oneJob(BX(c, 0, sub(U, c), V), pa, s, 1);
      if (P1 == NULL) { return NULL; }
      path *P2 = oneJob(BX(0, 0, c, V), pb, t, 0);
      return ( P2 ? zr(P1, P2, 0) : NULL );
    }
    case W_SEPY: {
      int r = c;
      if (s.y < r) {
        path *P1 = oneJob(BX(0, 0, U, r), pa, s, 1);
        if (P1 == NULL) { return NULL; }
        path *P2 = oneJob(BX(0, r, U, sub(V, r)), pb, t, 0);
        return ( P2 ? zr(P1, P2, 0) : NULL );
      }
      path *P1 = oneJob(BX(0, r, U, sub(V, r)), pb, s, 1);
      if (P1 == NULL) { return NULL; }
      path *P2 = oneJob(BX(0, 0, U, r), pa, t, 0);
      return ( P2 ? zr(P1, P2, 1) : NULL );
    }
    case W_PEELX: {
      if (c <= s.x) {
        cell np = pickC(C(c, sub(V, 1)), C(c, sub(V, 2)), col(pb));
        cell jc = C(sub(c, 1), np.y);
        path *PR = cGo(BX(0, 0, c, V), pb, jc);
        if (PR == NULL) { return NULL; }
        zres *z = wGo(n, 1, sub(U, c), V, C(sub(s.x, c), s.y), C(sub(t.x, c), t.y), C(sub(sub(U, c), 1), pa.y), C(0, np.y));
        if (z == NULL) { return NULL; }
        path *q1 = ptr(z->p1, c, 0), *q2 = ptr(z->p2, c, 0);
        return ( z->t ? zr(pcat(2, q1, prev(PR)), q2, 1) : zr(q1, pcat(2, PR, q2), 0) );
      }
      cell np = pickC(C(sub(c, 1), 0), C(sub(c, 1), 1), col(pa));
      cell jc = C(c, np.y);
      path *PR = cGo(BX(c, 0, sub(U, c), V), pa, jc);
      if (PR == NULL) { return NULL; }
      zres *z = wGo(n, lp, c, V, s, t, np, pb);
      if (z == NULL) { return NULL; }
      return ( z->t ? zr(z->p1, pcat(2, PR, z->p2), 1) : zr(pcat(2, z->p1, prev(PR)), z->p2, 0) );
    }
    default: {
      int r = c;
      if (r <= s.y) {
        cell np = pickC(C(sub(U, 1), r), C(sub(U, 2), r), col(pa));
        cell jc = C(np.x, sub(r, 1));
        path *PR = cGo(BX(0, 0, U, r), pa, jc);
        if (PR == NULL) { return NULL; }
        box Q = BX(0, r, U, sub(V, r));
        kk kq = { lp, lp };
        int sw = !lp;
        zres *z = wGo(n, !lp, fU(Q, sw), fV(Q, sw), ffr(Q, kq, sw, s), ffr(Q, kq, sw, t), ffr(Q, kq, sw, pb), ffr(Q, kq, sw, np));
        if (z == NULL) { return NULL; }
        path *q1 = pfto(z->p1, Q, kq, sw), *q2 = pfto(z->p2, Q, kq, sw);
        return ( z->t ? zr(pcat(2, q1, prev(PR)), q2, 0) : zr(q1, pcat(2, PR, q2), 1) );
      }
      cell np = pickC(C(0, sub(r, 1)), C(1, sub(r, 1)), col(pb));
      cell jc = C(np.x, r);
      path *PR = cGo(BX(0, r, U, sub(V, r)), pb, jc);
      if (PR == NULL) { return NULL; }
      zres *z = wGo(n, 0, U, r, s, t, pa, np);
      if (z == NULL) { return NULL; }
      return ( z->t ? zr(pcat(2, z->p1, prev(PR)), z->p2, 1) : zr(z->p1, pcat(2, PR, z->p2), 0) );
    }
  }
}

// `wGo n` with `wCan (wGo (n - 1))`.
//
static zres *wGo(int n, int lp, int U, int V, cell s, cell t, cell pa, cell pb) {
  if (n == 0) { return NULL; }
  if (!wGuard(lp, U, V, s, t, pa, pb)) { return NULL; }
  if (wSmall(U, V)) {
    zres *z = wTabT(lp, U, V, s, t, pa, pb);
    if (z) { return z; }
  }
  if (zLeaf(U, V)) { return NULL; }
  int k = 0, c = 0;
  if (!wPlan(lp, U, V, s, t, &k, &c)) { return NULL; }
  return wRun(n - 1, lp, U, V, s, t, pa, pb, k, c);
}

// ---------------------------------------------------------------------------
// Both ends interior, one path (TwoT.lean)

static path *tSep(int U, int V, cell s, cell t, int c, int j) {
  if ( (s.x < c) && (c <= t.x) ) {
    path *P1 = oneJob(BX(0, 0, c, V), C(sub(c, 1), j), s, 1);
    if (P1 == NULL) { return NULL; }
    path *P2 = oneJob(BX(c, 0, sub(U, c), V), C(c, j), t, 0);
    return ( P2 ? pcat(2, P1, P2) : NULL );
  }
  if ( (t.x < c) && (c <= s.x) ) {
    path *P1 = oneJob(BX(c, 0, sub(U, c), V), C(c, j), s, 1);
    if (P1 == NULL) { return NULL; }
    path *P2 = oneJob(BX(0, 0, c, V), C(sub(c, 1), j), t, 0);
    return ( P2 ? pcat(2, P1, P2) : NULL );
  }
  return NULL;
}

static path *tZoom(int n, int U, int V, cell s, cell t, int c, int r, int sp, int a) {
  if (!( (s.x < c) && (s.y < r) && (t.x < c) && (t.y < r) )) { return NULL; }
  if (!sp) {
    box R1 = BX(c, 0, sub(U, c), V), R2 = BX(0, r, c, sub(V, r));
    cell pa = pickC(C(sub(c, 1), 0), C(sub(c, 1), 1), ( a ? 0 : 1 ));
    cell j1 = C(c, pa.y);
    cell g = pickC(C(c, sub(V, 1)), C(c, sub(V, 2)), ( evenB(R1) ? 1 - col(j1) : col(j1) ));
    cell h1 = C(sub(c, 1), g.y);
    cell j2 = pickC(C(0, r), C(1, r), ( evenB(R2) ? 1 - col(h1) : col(h1) ));
    cell pb = C(j2.x, sub(r, 1));
    path *P1 = cGo(R1, j1, g);
    if (P1 == NULL) { return NULL; }
    path *P2 = cGo(R2, h1, j2);
    if (P2 == NULL) { return NULL; }
    zres *z = wGo(n, 0, c, r, s, t, pa, pb);
    if (z == NULL) { return NULL; }
    return ( z->t ? pcat(4, z->p1, prev(P2), prev(P1), z->p2) : pcat(4, z->p1, P1, P2, z->p2) );
  }
  box R1 = BX(0, r, U, sub(V, r)), R2 = BX(c, 0, sub(U, c), r);
  cell pb = pickC(C(0, sub(r, 1)), C(1, sub(r, 1)), ( a ? 0 : 1 ));
  cell j1 = C(pb.x, r);
  cell g = pickC(C(sub(U, 1), r), C(sub(U, 2), r), ( evenB(R1) ? 1 - col(j1) : col(j1) ));
  cell h1 = C(g.x, sub(r, 1));
  cell j2 = pickC(C(c, 0), C(c, 1), ( evenB(R2) ? 1 - col(h1) : col(h1) ));
  cell pa = C(sub(c, 1), j2.y);
  path *P1 = cGo(R1, j1, g);
  if (P1 == NULL) { return NULL; }
  path *P2 = cGo(R2, h1, j2);
  if (P2 == NULL) { return NULL; }
  zres *z = wGo(n, 0, c, r, s, t, pa, pb);
  if (z == NULL) { return NULL; }
  return ( z->t ? pcat(4, z->p1, P1, P2, z->p2) : pcat(4, z->p1, prev(P2), prev(P1), z->p2) );
}

static path *tUturn(int U, int V, cell s, cell t, int c, int r, int a) {
  if (!( (c <= s.x) && (c <= t.x) )) { return NULL; }
  box Rs = BX(0, 0, c, V);
  cell m0 = pickC(C(c, 0), C(c, 1), ( a ? 0 : 1 ));
  cell k0 = C(sub(c, 1), m0.y);
  cell k1 = pickC(C(sub(c, 1), sub(V, 1)), C(sub(c, 1), sub(V, 2)), ( evenB(Rs) ? 1 - col(k0) : col(k0) ));
  cell m1 = C(c, k1.y);
  box B0 = BX(c, 0, sub(U, c), r), B1 = BX(c, r, sub(U, c), sub(V, r));
  path *PC = cGo(Rs, k0, k1);
  if (PC == NULL) { return NULL; }
  if ( (s.y < r) && (r <= t.y) ) {
    path *P0 = oneJob(B0, m0, s, 1);
    if (P0 == NULL) { return NULL; }
    path *P1 = oneJob(B1, m1, t, 0);
    return ( P1 ? pcat(3, P0, PC, P1) : NULL );
  }
  if ( (t.y < r) && (r <= s.y) ) {
    path *P1 = oneJob(B1, m1, s, 1);
    if (P1 == NULL) { return NULL; }
    path *P0 = oneJob(B0, m0, t, 0);
    return ( P0 ? pcat(3, P1, prev(PC), P0) : NULL );
  }
  return NULL;
}

enum { T_SEP, T_ZOOM, T_UTURN };

static path *tRun(int n, int U, int V, cell s, cell t, int kind, kk k, int sw, int c, int r, int sp, int a) {
  box B = boxO(U, V);
  cell s1 = ffr(B, k, sw, s), t1 = ffr(B, k, sw, t);
  int U1 = fU(B, sw), V1 = fV(B, sw);
  path *P;
  if      (kind == T_SEP)  { P = tSep(U1, V1, s1, t1, c, r); }
  else if (kind == T_ZOOM) { P = tZoom(n, U1, V1, s1, t1, c, r, sp, a); }
  else                     { P = tUturn(U1, V1, s1, t1, c, r, a); }
  return ( P ? pfto(P, B, k, sw) : NULL );
}

#define TRY(expr) do { amark_t m_ = amark(); path *r_ = (expr); if (r_) { return r_; } arelease(m_); } while (0)

static int tCutsOrd(int L, int *out) {
  int n = 0;
  for (int d = 0; d <= L; d++) {
    int cs[2] = { sub(half(L), d), half(L) + d + 1 };
    for (int i = 0; i < 2; i++) { if ((4 <= cs[i]) && (cs[i] + 4 <= L)) { out[n++] = cs[i]; } }
  }
  return n;
}

static void tJOrder(int U, int V, cell s, cell t, int sw, int *js) {
  int W = ( sw ? U : V );
  int pSum = ( sw ? (s.x + t.x) : (s.y + t.y) );
  if (pSum < W) { js[0] = sub(W, 1); js[1] = sub(W, 2); js[2] = 0; js[3] = 1; }
  else          { js[0] = 0; js[1] = 1; js[2] = sub(W, 1); js[3] = sub(W, 2); }
}

// `tCan`: the candidates of `tCandsOrd` in order, the first that returns a path.
//
static path *tCan(int U, int V, cell s, cell t) {
  if (!(mem(boxO(U, V), s) && mem(boxO(U, V), t))) { return NULL; }
  int n = U + V + 1;
  kk k00 = { 0, 0 };
  int swOrder[2];
  if      (3 * U > 4 * V) { swOrder[0] = 0; swOrder[1] = 1; }
  else if (3 * V > 4 * U) { swOrder[0] = 1; swOrder[1] = 0; }
  else if ((sub(s.y, t.y) + sub(t.y, s.y)) > (sub(s.x, t.x) + sub(t.x, s.x))) { swOrder[0] = 1; swOrder[1] = 0; }
  else                    { swOrder[0] = 0; swOrder[1] = 1; }
  int spOrder[2];
  if (V <= U) { spOrder[0] = 0; spOrder[1] = 1; }
  else        { spOrder[0] = 1; spOrder[1] = 0; }
  int *tU = (int *)aalloc(sizeof(int) * (size_t)(2 * U + 4));
  int *tV = (int *)aalloc(sizeof(int) * (size_t)(2 * V + 4));
  int *mU = (int *)aalloc(sizeof(int) * (size_t)(2 * U + 4));
  int *mV = (int *)aalloc(sizeof(int) * (size_t)(2 * V + 4));
  int ntU = tCutsOrd(U, tU), ntV = tCutsOrd(V, tV);
  int nmU = cutsM(U, mU), nmV = cutsM(V, mV);
  // Pass 1: centered aspect-safe sep
  //
  for (int si = 0; si < 2; si++) {
    int sw = swOrder[si];
    int L = ( sw ? V : U ), W = ( sw ? U : V );
    int *tL = ( sw ? tV : tU ), ntL = ( sw ? ntV : ntU );
    int js[4];
    tJOrder(U, V, s, t, sw, js);
    for (int ic = 0; ic < ntL; ic++) {
      int c = tL[ic];
      if (!( (3 * L <= 8 * c) && (8 * c <= 5 * L) && shapeOK(BX(0, 0, c, W)) && shapeOK(BX(0, 0, sub(L, c), W)) )) { continue; }
      for (int i = 0; i < 4; i++) { TRY(tRun(n, U, V, s, t, T_SEP, k00, sw, c, js[i], 0, 0)); }
    }
  }
  // Pass 2: centered quadrant zoom
  //
  for (int ki = 0; ki < 4; ki++) {
    for (int ic = 0; ic < nmU; ic++) {
      int c = mU[ic];
      for (int ir = 0; ir < nmV; ir++) {
        int r = mV[ir];
        if (!shapeOK(BX(0, 0, c, r))) { continue; }
        for (int spi = 0; spi < 2; spi++) {
          for (int a = 0; a < 2; a++) { TRY(tRun(n, U, V, s, t, T_ZOOM, CORNERS[ki], 0, c, r, spOrder[spi], a)); }
        }
      }
    }
  }
  // Pass 3: other aspect-safe sep
  //
  for (int si = 0; si < 2; si++) {
    int sw = swOrder[si];
    int L = ( sw ? V : U ), W = ( sw ? U : V );
    int *tL = ( sw ? tV : tU ), ntL = ( sw ? ntV : ntU );
    int js[4];
    tJOrder(U, V, s, t, sw, js);
    for (int ic = 0; ic < ntL; ic++) {
      int c = tL[ic];
      if (!( !((3 * L <= 8 * c) && (8 * c <= 5 * L)) && shapeOK(BX(0, 0, c, W)) && shapeOK(BX(0, 0, sub(L, c), W)) )) { continue; }
      for (int i = 0; i < 4; i++) { TRY(tRun(n, U, V, s, t, T_SEP, k00, sw, c, js[i], 0, 0)); }
    }
  }
  // Pass 4: remaining zoom
  //
  for (int ki = 0; ki < 4; ki++) {
    for (int ic = 0; ic < ntU; ic++) {
      for (int ir = 0; ir < ntV; ir++) {
        for (int spi = 0; spi < 2; spi++) {
          for (int a = 0; a < 2; a++) { TRY(tRun(n, U, V, s, t, T_ZOOM, CORNERS[ki], 0, tU[ic], tV[ir], spOrder[spi], a)); }
        }
      }
    }
  }
  // Pass 5: thin sep
  //
  for (int si = 0; si < 2; si++) {
    int sw = swOrder[si];
    int L = ( sw ? V : U ), W = ( sw ? U : V );
    int *tL = ( sw ? tV : tU ), ntL = ( sw ? ntV : ntU );
    int js[4];
    tJOrder(U, V, s, t, sw, js);
    for (int ic = 0; ic < ntL; ic++) {
      int c = tL[ic];
      if (shapeOK(BX(0, 0, c, W)) && shapeOK(BX(0, 0, sub(L, c), W))) { continue; }
      for (int i = 0; i < 4; i++) { TRY(tRun(n, U, V, s, t, T_SEP, k00, sw, c, js[i], 0, 0)); }
    }
  }
  // Pass 6: U-turns
  //
  for (int si = 0; si < 2; si++) {
    int sw = swOrder[si];
    int *tL = ( sw ? tV : tU ), ntL = ( sw ? ntV : ntU );
    int *tW = ( sw ? tU : tV ), ntW = ( sw ? ntU : ntV );
    for (int ki = 0; ki < 4; ki++) {
      for (int ic = 0; ic < ntL; ic++) {
        for (int ir = 0; ir < ntW; ir++) {
          for (int a = 0; a < 2; a++) { TRY(tRun(n, U, V, s, t, T_UTURN, CORNERS[ki], sw, tL[ic], tW[ir], 0, a)); }
        }
      }
    }
  }
  return NULL;
}

// ---------------------------------------------------------------------------
// IPS paths (GridHam package, IPSCompute.lean)

static path *primeLookup(int w, int h, cell s, cell t) {
  int k1 = w * 16 + h, k2 = ((s.x * 8 + s.y) * 8 + t.x) * 8 + t.y;
  int lo = 0, hi = prime_n - 1;
  while (lo <= hi) {
    int mid = (lo + hi) / 2;
    const prow *r = prime_rows + mid;
    if ( (r->k1 == k1) && (r->k2 == k2) ) {
      path *P = pnew(r->n);
      for (int i = 0; i < r->n; i++) { P->c[i] = C(r->cells[2 * i], r->cells[2 * i + 1]); }
      return P;
    }
    if ( (r->k1 < k1) || ((r->k1 == k1) && (r->k2 < k2)) ) { lo = mid + 1; }
    else { hi = mid - 1; }
  }
  return pnew(0);
}

static int notPrime(int w, int h) {
  return !( ((w <= 3) && (h <= 3)) || ((w == 4) && (h == 4)) || ((w == 4) && (h == 5)) || ((w == 5) && (h == 4)) );
}

static int rChoice(int sx, int sy, int h) {
  if (((sx + sy) % 2) == 0) { return 0; }
  return ( ((sx == 0) && (sy == 1) && (1 < sub(h, 1))) ? 3 : 1 );
}

// `colSeg c lo k`: column c from row lo + k down to row lo.
//
static path *colSeg(int c, int lo, int k) {
  path *P = pnew(k + 1);
  for (int i = 0; i <= k; i++) { P->c[i] = C(c, lo + k - i); }
  return P;
}

static path *rightDetour(int w, int h, int y) {
  return pcat(3, colSeg(w, 0, y), prev(colSeg(w + 1, 0, sub(h, 1))), colSeg(w, y + 1, sub(sub(h, 1), y + 1)));
}

static path *stripRightP(int w, int h, path *p) {
  int X = sub(w, 3);
  for (int i = 0; i + 1 < p->n; i++) {
    cell a = p->c[i], b = p->c[i + 1];
    if ( (a.x == X) && (b.x == X) ) {
      path *l1 = pslice(p, 0, i), *l2 = pslice(p, i + 2, p->n);
      if (b.y == a.y + 1) { return pcat(5, l1, pone(a), rightDetour(sub(w, 2), h, a.y), pone(b), l2); }
      return prev(pcat(5, prev(l2), pone(b), rightDetour(sub(w, 2), h, b.y), pone(a), prev(l1)));
    }
  }
  return p;
}

static path *preflectX(path *Q, int w) {
  path *P = pnew(Q->n);
  for (int i = 0; i < Q->n; i++) { P->c[i] = C(sub(sub(w, 1), Q->c[i].x), Q->c[i].y); }
  return P;
}

static path *ipsSolve(int n, int w, int h, cell s, cell t);

static path *ipsNorm(int n, int w, int h, cell s, cell t) {
  if (!notPrime(w, h)) { return primeLookup(w, h, s, t); }
  if (2 <= s.x) {
    path *q = ipsSolve(n, sub(w, 2), h, C(sub(s.x, 2), s.y), C(sub(t.x, 2), t.y));
    return preflectX(stripRightP(w, h, preflectX(q, sub(w, 2))), w);
  }
  if (t.x + 2 < w) { return stripRightP(w, h, ipsSolve(n, sub(w, 2), h, s, t)); }
  int r = rChoice(s.x, s.y, h);
  return pcat(2, ipsSolve(n, 2, h, s, C(1, r)), ptr(ipsSolve(n, sub(w, 2), h, C(0, r), C(sub(t.x, 2), t.y)), 2, 0));
}

// `ipsSolve n`; the solver passed to `ipsNorm` is `ipsSolve (n - 1)`.
//
static path *ipsSolve(int n, int w, int h, cell s, cell t) {
  if (n == 0) { return pnew(0); }
  if (h <= w) { return ( (s.x <= t.x) ? ipsNorm(n - 1, w, h, s, t) : prev(ipsNorm(n - 1, w, h, t, s)) ); }
  cell S = cswap(s), T = cswap(t);
  return pswap( (S.x <= T.x) ? ipsNorm(n - 1, h, w, S, T) : prev(ipsNorm(n - 1, h, w, T, S)) );
}

static path *ipsBox(box B, cell s, cell t) {
  return ptr(ipsSolve(B.w + B.h, B.w, B.h, C(sub(s.x, B.x0), sub(s.y, B.y0)), C(sub(t.x, B.x0), sub(t.y, B.y0))), B.x0, B.y0);
}

int stg_acceptable(int w, int h, int sx, int sy, int tx, int ty) {
  cell s = C(sx, sy), t = C(tx, ty);
  int ps = (sx + sy) % 2, pt = (tx + ty) % 2;
  int cc = ( (((w * h) % 2) == 1) ? ((ps == 0) && (pt == 0)) : (ps != pt) );
  int forb = 0;
  if ( (w == 1) || (h == 1) ) {
    int isW = (w == 1);
    int bound = ( isW ? h : w );
    cell far = ( isW ? C(0, sub(bound, 1)) : C(sub(bound, 1), 0) );
    forb = !( (ceq(s, C(0, 0)) && ceq(t, far)) || (ceq(s, far) && ceq(t, C(0, 0))) );
  }
  else if ( (w == 2) || (h == 2) ) {
    cell k[4] = { C(0, 0), C(sub(w, 1), 0), C(0, sub(h, 1)), C(sub(w, 1), sub(h, 1)) };
    int cs = 0, ct = 0;
    for (int i = 0; i < 4; i++) { cs |= ceq(s, k[i]); ct |= ceq(t, k[i]); }
    forb = ( !cs && !ct && (((w == 2) && (s.y == t.y)) || ((h == 2) && (s.x == t.x))) );
  }
  else if ( (w == 3) || (h == 3) ) {
    int isW = (w == 3);
    int oppDim = ( isW ? h : w );
    if ( ((oppDim % 2) == 0) && (ps != pt) ) {
      int c0 = ( isW ? s.y : s.x ), c1 = ( isW ? t.y : t.x );
      int oppCoord = ( isW ? s.x : s.y );
      int isGreater = ( c1 < c0 );
      int distance = ( isGreater ? c0 - c1 : c1 - c0 );
      int distSat = ( (oppCoord == 1) ? (distance > 0) : (distance > 1) );
      forb = ( distSat && ((isGreater && (ps != 1)) || (!isGreater && (ps != 0))) );
    }
  }
  return ( cc && !forb );
}

// ---------------------------------------------------------------------------
// The rules' path (Path.lean)

static path *stgPath(box B, cell s, cell t) {
  kk k;
  path *P;
  if (inv1(B, s, t)) { P = stPath(B, s, t); }
  else if (nearK(B, s, &k)) { P = onePath(B, s, t); }
  else if (nearK(B, t, &k)) {
    P = onePath(B, t, s);
    if (P) { P = prev(P); }
  }
  else {
    P = tCan(B.w, B.h, C(sub(s.x, B.x0), sub(s.y, B.y0)), C(sub(t.x, B.x0), sub(t.y, B.y0)));
    if (P) { P = ptr(P, B.x0, B.y0); }
  }
  return ( P ? P : ipsBox(B, s, t) );
}

// ---------------------------------------------------------------------------
// Long boxes (Long.lean)

static int lsw(box B) { return ( B.h < B.w ); }
static int clampN(int v, int lo, int hi) { return imax(lo, imin(v, hi)); }
static int abL(int U) { return imax(8, (U + 2) / 3); }
static int needC(box L, cell a) { return ( evenB(L) ? 1 - col(a) : (L.x0 + L.y0) % 2 ); }

static path *lcGo(int n, box B, cell a, cell b);

// `lcCan (lcGo n)`.
//
static path *lcCan(int n, int U, int V, cell a, cell b) {
  if (V <= b.y + 2) {
    int m = ( ((U % 2) == 1) ? sub(half(V), half(V) % 2) : half(V) );
    box L = BX(0, 0, U, m);
    int jx = ( (b.x <= 1) ? 0 : sub(U, 2) );
    cell j = pickC(C(jx, sub(m, 1)), C(jx + 1, sub(m, 1)), needC(L, a));
    path *P1 = lcGo(n, L, a, j);
    if (P1 == NULL) { return NULL; }
    path *P2 = lcGo(n, BX(0, m, U, sub(V, m)), C(j.x, m), b);
    return ( P2 ? pcat(2, P1, P2) : NULL );
  }
  int c = ( ((V % 2) == 1) ? sub(half(U), half(U) % 2) : half(U) );
  box L = BX(0, 0, c, V);
  cell j = pickC(C(sub(c, 1), sub(V, 1)), C(sub(c, 1), sub(V, 2)), needC(L, a));
  path *P1 = lcGo(n, L, a, j);
  if (P1 == NULL) { return NULL; }
  path *P2 = lcGo(n, BX(c, 0, sub(U, c), V), C(c, j.y), b);
  return ( P2 ? pcat(2, P1, P2) : NULL );
}

static path *lcGo(int n, box B, cell a, cell b) {
  if (n == 0) { return NULL; }
  if (inv1(B, a, b)) { return stPath(B, a, b); }
  if (shapeOK(B)) { return NULL; }
  kk k, kb;
  if (!nearK(B, a, &k) || !nearK(B, b, &kb)) { return NULL; }
  int sw = lsw(B);
  path *P = lcCan(n - 1, fU(B, sw), fV(B, sw), ffr(B, k, sw, a), ffr(B, k, sw, b));
  return ( P ? pfto(P, B, k, sw) : NULL );
}

static zres *wAt(int n, box M, kk k, int sw, int lp, cell s, cell t, cell pa, cell pb) {
  if (!(mem(M, s) && mem(M, t) && mem(M, pa) && mem(M, pb))) { return NULL; }
  zres *z = wGo(n, lp, fU(M, sw), fV(M, sw), ffr(M, k, sw, s), ffr(M, k, sw, t), ffr(M, k, sw, pa), ffr(M, k, sw, pb));
  return ( z ? zr(pfto(z->p1, M, k, sw), pfto(z->p2, M, k, sw), z->t) : NULL );
}

static path *ringJoin(zres *z, path *Q) { return ( z->t ? pcat(3, z->p1, prev(Q), z->p2) : pcat(3, z->p1, Q, z->p2) ); }

static path *ringO(int n, int W, int ws, int y0, int H, int V, cell s, cell t) {
  box M = BX(0, y0, W, H), S = BX(W, y0, ws, sub(V, y0)), A = BX(0, y0 + H, W, sub(sub(V, y0), H));
  if (!( (4 <= W) && (4 <= ws) && (4 <= H) && (y0 + H + 4 <= V) && shapeOK(M) && evenB(M) )) { return NULL; }
  cell pas[2] = { C(sub(W, 1), y0), C(sub(W, 1), y0 + 1) };
  cell pbs[2] = { C(0, sub(y0 + H, 1)), C(1, sub(y0 + H, 1)) };
  int rys[2] = { sub(V, 1), sub(V, 2) };
  kk k00 = { 0, 0 };
  for (int i = 0; i < 2; i++) {
    for (int j = 0; j < 2; j++) {
      amark_t m = amark();
      zres *z = wAt(W + H + 1, M, k00, 0, 0, s, t, pas[i], pbs[j]);
      if (z == NULL) { arelease(m); continue; }
      for (int q = 0; q < 2; q++) {
        amark_t m2 = amark();
        path *PS = lcGo(n, S, C(W, pas[i].y), C(W, rys[q]));
        if (PS) {
          path *PA = lcGo(n, A, C(sub(W, 1), rys[q]), C(pbs[j].x, y0 + H));
          if (PA) { return ringJoin(z, pcat(2, PS, PA)); }
        }
        arelease(m2);
      }
      arelease(m);
    }
  }
  return NULL;
}

static path *ringP(int n, int W, int ws, int a, int H, int V, cell s, cell t) {
  box M = BX(0, a, W, H), D = BX(0, 0, W, a), S = BX(W, 0, ws, V), A = BX(0, a + H, W, sub(sub(V, a), H));
  if (!( (4 <= W) && (4 <= ws) && (4 <= a) && (4 <= H) && (a + H + 4 <= V) && shapeOK(M) && evenB(M) )) { return NULL; }
  cell pas[2] = { C(sub(W, 1), sub(a + H, 1)), C(sub(W, 2), sub(a + H, 1)) };
  cell pbs[2] = { C(0, a), C(1, a) };
  int sys_[2] = { sub(V, 1), sub(V, 2) };
  kk k10 = { 1, 0 };
  for (int i = 0; i < 2; i++) {
    for (int j = 0; j < 2; j++) {
      amark_t m = amark();
      zres *z = wAt(W + H + 1, M, k10, 1, 1, s, t, pas[i], pbs[j]);
      if (z == NULL) { arelease(m); continue; }
      for (int dy = 0; dy < 2; dy++) {
        for (int q = 0; q < 2; q++) {
          amark_t m2 = amark();
          path *PD = lcGo(n, D, C(pbs[j].x, sub(a, 1)), C(sub(W, 1), dy));
          path *PS = ( PD ? lcGo(n, S, C(W, dy), C(W, sys_[q])) : NULL );
          path *PA = ( PS ? lcGo(n, A, C(sub(W, 1), sys_[q]), C(pas[i].x, a + H)) : NULL );
          if (PA) { return ringJoin(z, pcat(3, prev(PA), prev(PS), prev(PD))); }
          arelease(m2);
        }
      }
      arelease(m);
    }
  }
  return NULL;
}

static void wsL(int U, int *ws) { ws[0] = half(U); ws[1] = half(U) + 1; ws[2] = imax(4, U / 4); ws[3] = imax(4, U / 4) + 1; }

static path *lsGoW(int n, box B, cell p, cell x, int inner);

// `lsCan (lcGo n) ls n`, with `ls` = `lsGo1 (n - 1)` when `inner`, else none.
//
static path *lsCan(int n, int inner, int U, int V, cell p, cell x) {
  box O = boxO(U, V);
  kk k10 = { 1, 0 };
  if (!(mem(O, p) && mem(O, x))) { return NULL; }
  kk kx;
  // 1. x next to a corner: a corner job
  //
  if (nearK(O, x, &kx)) { TRY(lcGo(n, O, p, x)); }
  // 2. a top part with x, a corner job below
  //
  {
    int hts[4] = { 3 * U, sub(3 * U, 1), sub(V, abL(U)), sub(sub(V, abL(U)), 1) };
    for (int i = 0; i < 4; i++) {
      int ht = hts[i];
      if (!( (abL(U) <= sub(V, ht)) && (ht + 4 <= V) && (sub(V, ht) <= x.y) && (ht <= 3 * U) )) { continue; }
      int m = sub(V, ht);
      box L = BX(0, 0, U, m);
      cell j = pickC(C(sub(U, 1), sub(m, 1)), C(sub(U, 2), sub(m, 1)), needC(L, p));
      amark_t mk = amark();
      path *P1 = lcGo(n, L, p, j);
      path *P2 = ( P1 ? onePath(BX(0, m, U, ht), C(j.x, m), x) : NULL );
      if (P2) { return pcat(2, P1, P2); }
      arelease(mk);
    }
  }
  int ws[4];
  wsL(U, ws);
  // 3. a ring with p in the two-path box
  //
  for (int i = 0; i < 4; i++) {
    for (int dh = 0; dh < 2; dh++) {
      int H = imax(x.y + 1, sub(U, ws[i])) + dh;
      if ( (x.x + ws[i] < U) && (H <= 3 * sub(U, ws[i])) && (H + abL(U) <= V) ) { TRY(ringO(n, sub(U, ws[i]), ws[i], 0, H, V, p, x)); }
    }
  }
  // 4. a ring with a corner job below the two-path box, the strip away from x
  //
  {
    int mr = ( half(U) <= x.x );
    cell p1 = ( mr ? ffr(O, k10, 0, p) : p ), x1 = ( mr ? ffr(O, k10, 0, x) : x );
    int amin = imax(8, (U + 2) / 3);
    for (int i = 0; i < 4; i++) {
      for (int dh = 0; dh < 2; dh++) {
        for (int da = 0; da < 2; da++) {
          int H = sub(U, ws[i]) + dh;
          int a = clampN(sub(x1.y, half(H)), amin, sub(sub(V, 4), H)) + da;
          if (!( (a <= x1.y) && (x1.y < a + H) && (a + H + abL(U) <= V) )) { continue; }
          for (int ex = 0; ex < 2; ex++) {
            amark_t mk = amark();
            path *P0 = lcGo(n, BX(0, 0, U, a), p1, C(ex, sub(a, 1)));
            path *P1 = ( P0 ? ringO(n, sub(U, ws[i]), ws[i], a, H, V, C(ex, a), x1) : NULL );
            if (P1) {
              path *P = pcat(2, P0, P1);
              return ( mr ? pffr(P, O, k10, 0) : P );
            }
            arelease(mk);
          }
        }
      }
    }
  }
  // 5. a column split: a corner job up the left column, a one-interior job down the right
  //
  {
    int cs[3] = { half(U), half(U) + 1, sub(half(U), 1) };
    for (int i = 0; i < 3; i++) {
      int c = cs[i];
      if (!( (c <= x.x) && (4 <= c) && (c + 4 <= U) )) { continue; }
      box L = BX(0, 0, c, V);
      cell j = pickC(C(sub(c, 1), sub(V, 1)), C(sub(c, 1), sub(V, 2)), needC(L, p));
      amark_t mk = amark();
      path *P1 = lcGo(n, L, p, j);
      path *P2 = ( (P1 && inner) ? lsGoW(n - 1, BX(c, 0, sub(U, c), V), C(c, j.y), x, 0) : NULL );
      if (P2) { return pcat(2, P1, P2); }
      arelease(mk);
    }
  }
  return NULL;
}

// `lsGo n` (inner = 1) and `lsGo1 n` (inner = 0).
//
static path *lsGoW(int n, box B, cell p, cell x, int inner) {
  if (n == 0) { return NULL; }
  if (shapeOK(B)) { return onePath(B, p, x); }
  if (!mem(B, x)) { return NULL; }
  kk k;
  if (!nearK(B, p, &k)) { return NULL; }
  int sw = lsw(B);
  path *P = lsCan(n, inner, fU(B, sw), fV(B, sw), ffr(B, k, sw, p), ffr(B, k, sw, x));
  return ( P ? pfto(P, B, k, sw) : NULL );
}

static path *ltSplit(int n, int U, int V, cell s, cell t) {
  cell lo = ( (s.y <= t.y) ? s : t ), hi = ( (s.y <= t.y) ? t : s );
  int m0 = clampN(half(V), lo.y + 1, hi.y);
  int ms[3] = { m0, m0 + 1, sub(m0, 1) };
  for (int i = 0; i < 3; i++) {
    int m = ms[i];
    if (!( (lo.y < m) && (m <= hi.y) && (abL(U) <= m) && (abL(U) <= sub(V, m)) )) { continue; }
    box L = BX(0, 0, U, m);
    int jxs[2] = { 0, sub(U, 2) };
    for (int q = 0; q < 2; q++) {
      cell j = pickC(C(jxs[q], sub(m, 1)), C(jxs[q] + 1, sub(m, 1)), needC(L, lo));
      amark_t mk = amark();
      path *P1 = lsGoW(n, L, j, lo, 1);
      path *P2 = ( P1 ? lsGoW(n, BX(0, m, U, sub(V, m)), C(j.x, m), hi, 1) : NULL );
      if (P2) {
        path *P = pcat(2, prev(P1), P2);
        return ( (s.y <= t.y) ? P : prev(P) );
      }
      arelease(mk);
    }
  }
  return NULL;
}

static path *bandCan(int n, int U, int V, cell s, cell t) {
  int l = imin(s.y, t.y), h = imax(s.y, t.y);
  int ab = imax(8, (U + 2) / 3);
  int H0 = imax(4, ( (l <= ab) ? imax(h + 1, U / 3) : imax(h - l + 1, U / 3) ));
  for (int dh = 0; dh < 2; dh++) {
    for (int da = 0; da < 2; da++) {
      int H = H0 + dh;
      int a = ( (l <= ab) ? 0 : clampN(sub(l, half(sub(H, h - l + 1))), ab, sub(sub(V, 4), H)) + da );
      if ( ((a == 0) && (da == 1)) || (l < a) || (a + H <= h) || (V < a + H + abL(U)) ) { continue; }
      int cw = imax(4, (H + 2) / 3);
      int bb = a + H;
      for (int d1 = 0; d1 < 2; d1++) {
        for (int d2 = 0; d2 < 2; d2++) {
          int c1 = imax(imax(s.x + 1, cw), imin(U / 3, sub(t.x, cw))) + d1;
          if (a == 0) {
            if ( (d2 == 1) || (t.x < c1) || (U < c1 + 4) || !shapeOK(BX(0, 0, c1, H)) || !shapeOK(BX(c1, 0, sub(U, c1), H)) ) { continue; }
            for (int u = 0; u < 2; u++) {
              for (int v = 0; v < 2; v++) {
                amark_t mk = amark();
                path *P1 = onePath(BX(0, 0, c1, H), C(u, sub(H, 1)), s);
                path *P2 = ( P1 ? lcGo(n, BX(0, H, U, sub(V, H)), C(u, H), C(sub(sub(U, 1), v), H)) : NULL );
                path *P3 = ( P2 ? onePath(BX(c1, 0, sub(U, c1), H), C(sub(sub(U, 1), v), sub(H, 1)), t) : NULL );
                if (P3) { return pcat(3, prev(P1), P2, P3); }
                arelease(mk);
              }
            }
            continue;
          }
          int c2 = sub(imin(imin(t.x, sub(U, cw)), imax(sub(U, U / 3), c1 + cw)), d2);
          if ( (c2 < c1 + cw) || (t.x < c2) || !shapeOK(BX(0, a, c1, H)) || !shapeOK(BX(c1, a, sub(c2, c1), H)) ||
               !shapeOK(BX(c2, a, sub(U, c2), H)) ) { continue; }
          for (int u = 0; u < 2; u++) {
            for (int v = 0; v < 2; v++) {
              for (int z = 0; z < 2; z++) {
                for (int y = 0; y < 2; y++) {
                  amark_t mk = amark();
                  path *P1 = onePath(BX(0, a, c1, H), C(u, sub(bb, 1)), s);
                  path *P2 = ( P1 ? lsGoW(n, BX(0, bb, U, sub(V, bb)), C(u, bb), C(sub(sub(c2, 1), v), bb), 1) : NULL );
                  path *P3 = ( P2 ? cGo(BX(c1, a, sub(c2, c1), H), C(sub(sub(c2, 1), v), sub(bb, 1)), C(c1 + z, a)) : NULL );
                  path *P4 = ( P3 ? lsGoW(n, BX(0, 0, U, a), C(sub(sub(U, 1), y), sub(a, 1)), C(c1 + z, sub(a, 1)), 1) : NULL );
                  path *P5 = ( P4 ? onePath(BX(c2, a, sub(U, c2), H), C(sub(sub(U, 1), y), a), t) : NULL );
                  if (P5) { return pcat(5, prev(P1), P2, P3, prev(P4), P5); }
                  arelease(mk);
                }
              }
            }
          }
        }
      }
    }
  }
  return NULL;
}

static path *ringCan(int n, int U, int V, cell s, cell t) {
  int l = imin(s.y, t.y), h = imax(s.y, t.y);
  int ws[4];
  wsL(U, ws);
  for (int i = 0; i < 4; i++) {
    int W = sub(U, ws[i]);
    if ( (W <= s.x) || (W <= t.x) ) { continue; }
    for (int dh = 0; dh < 2; dh++) {
      int H = imax(h + 1, W) + dh;
      if ( (H <= 3 * W) && (H + abL(U) <= V) ) { TRY(ringO(n, W, ws[i], 0, H, V, s, t)); }
    }
    for (int dh = 0; dh < 2; dh++) {
      for (int da = 0; da < 2; da++) {
        int H = imax(h - l + 2, W) + dh;
        int a1 = clampN(sub(l, half(sub(H, h - l + 1))), 8, sub(sub(V, 4), H));
        int a2 = ( ((l <= a1) && (9 <= l)) ? sub(l, 1) : a1 );
        int a = sub(a2, da);
        if ( (H <= 3 * W) && (imax(8, U / 6) <= a) && (a <= l) && (h < a + H) && (a + H + abL(U) <= V) ) {
          TRY(ringP(n, W, ws[i], a, H, V, s, t));
        }
      }
    }
  }
  return NULL;
}

static path *ltCan(int n, int U, int V, cell s, cell t) {
  box O = boxO(U, V);
  kk k01 = { 0, 1 }, k10 = { 1, 0 };
  if (!(mem(O, s) && mem(O, t))) { return NULL; }
  TRY(ltSplit(n, U, V, s, t));
  for (int fl = 0; fl < 2; fl++) {
    cell f1 = ( fl ? ffr(O, k01, 0, s) : s ), f2 = ( fl ? ffr(O, k01, 0, t) : t );
    amark_t mk = amark();
    path *b = NULL;
    if      (f1.x < f2.x) { b = bandCan(n, U, V, f1, f2); }
    else if (f2.x < f1.x) { b = bandCan(n, U, V, f2, f1); if (b) { b = prev(b); } }
    if (b) { return ( fl ? pffr(b, O, k01, 0) : b ); }
    arelease(mk);
    for (int sd = 0; sd < 2; sd++) {
      amark_t m2 = amark();
      path *g = ( sd ? ringCan(n, U, V, ffr(O, k10, 0, f1), ffr(O, k10, 0, f2)) : ringCan(n, U, V, f1, f2) );
      if (g) {
        if (sd) { g = pffr(g, O, k10, 0); }
        return ( fl ? pffr(g, O, k01, 0) : g );
      }
      arelease(m2);
    }
  }
  return NULL;
}

static path *longPath(box B, cell s, cell t) {
  kk k;
  if (nearK(B, s, &k)) { return lsGoW(B.w + B.h + 1, B, s, t, 1); }
  if (nearK(B, t, &k)) {
    path *P = lsGoW(B.w + B.h + 1, B, t, s, 1);
    return ( P ? prev(P) : NULL );
  }
  int sw = lsw(B);
  kk k00 = { 0, 0 };
  if (!(mem(B, s) && mem(B, t))) { return NULL; }
  path *P = ltCan(B.w + B.h + 1, fU(B, sw), fV(B, sw), ffr(B, k00, sw, s), ffr(B, k00, sw, t));
  return ( P ? pfto(P, B, k00, sw) : NULL );
}

// ---------------------------------------------------------------------------
// Narrow long boxes (Narrow.lean)

static path *spliceAt(cell c, cell c1, path *Q, path *L) {
  for (int i = 0; i + 1 < L->n; i++) {
    cell x = L->c[i], y = L->c[i + 1];
    if      (ceq(x, c) && ceq(y, c1)) { return pcat(5, pslice(L, 0, i), pone(c), Q, pone(c1), pslice(L, i + 2, L->n)); }
    else if (ceq(x, c1) && ceq(y, c)) { return pcat(5, pslice(L, 0, i), pone(c1), prev(Q), pone(c), pslice(L, i + 2, L->n)); }
  }
  return L;
}

static int minExcH(int U) {
  int m = imax(4, (U + 2) / 3);
  return m + (m % 2);
}

static int singleMax(int U) { return imin(3 * U, imax(2 * minExcH(U), U + half(U))); }

static path *excTileGo(int fuel, int U, int H) {
  if (fuel == 0) { return pnew(0); }
  if (H <= singleMax(U)) {
    path *P = onePath(boxO(U, H), C(0, 0), C(1, 0));
    return ( P ? P : pnew(0) );
  }
  int h0 = U + (U % 2);
  int h1 = ( (sub(H, h0) < minExcH(U)) ? sub(half(H), half(H) % 2) : h0 );
  path *Pbot = onePath(boxO(U, h1), C(0, 0), C(1, 0));
  if (Pbot == NULL) { Pbot = pnew(0); }
  kk k10 = { 1, 0 };
  path *Ptop = pfto(excTileGo(fuel - 1, U, sub(H, h1)), BX(0, h1, U, sub(H, h1)), k10, 0);
  return spliceAt(C(sub(U, 1), sub(h1, 1)), C(sub(U, 2), sub(h1, 1)), Ptop, Pbot);
}

static path *excTile(int U, int H) { return excTileGo(H, U, H); }

static int ny0(int U, cell s) { return ( (minExcH(U) + 4 <= s.y) ? sub(sub(s.y, 4), sub(s.y, 4) % 2) : 0 ); }
static int ny1(int U, int V, cell t) { return ( (t.y + 5 + minExcH(U) <= V) ? t.y + 5 + sub(V, t.y + 5) % 2 : V ); }
static int na(int U, cell s) { return s.y + 4 + sub(s.y + 4, ny0(U, s)) % 2; }
static int nb(int U, cell s, cell t) { return sub(sub(t.y, 3), sub(sub(t.y, 3), na(U, s)) % 2); }
static cell nE(int U, cell s) { return pickC(C(0, sub(na(U, s), 1)), C(1, sub(na(U, s), 1)), 1 - col(s)); }
static cell nF(int U, cell s, cell t) { return pickC(C(sub(U, 1), sub(nb(U, s, t), 1)), C(sub(U, 2), sub(nb(U, s, t), 1)), 1 - col(C(nE(U, s).x, na(U, s)))); }

static path *nCore(int U, int V, cell s, cell t) {
  if (sub(t.y, s.y) <= 12) { return stgPath(BX(0, ny0(U, s), U, sub(ny1(U, V, t), ny0(U, s))), s, t); }
  path *L = lcGo(U + V + 1, BX(0, na(U, s), U, sub(nb(U, s, t), na(U, s))), C(nE(U, s).x, na(U, s)), nF(U, s, t));
  return pcat(3, stgPath(BX(0, ny0(U, s), U, sub(na(U, s), ny0(U, s))), s, nE(U, s)), ( L ? L : pnew(0) ),
              stgPath(BX(0, nb(U, s, t), U, sub(ny1(U, V, t), nb(U, s, t))), C(nF(U, s, t).x, nb(U, s, t)), t));
}

static path *nCan(int U, int V, cell s, cell t) {
  int y1 = ny1(U, V, t), y0 = ny0(U, s);
  path *P1 = nCore(U, V, s, t);
  if (y1 < V) {
    kk k10 = { 1, 0 };
    P1 = spliceAt(C(sub(U, 1), sub(y1, 1)), C(sub(U, 2), sub(y1, 1)), pfto(excTile(U, sub(V, y1)), BX(0, y1, U, sub(V, y1)), k10, 0), P1);
  }
  if (0 < y0) {
    kk k01 = { 0, 1 };
    P1 = spliceAt(C(0, y0), C(1, y0), pfto(excTile(U, y0), boxO(U, y0), k01, 0), P1);
  }
  return P1;
}

static path *narrowPath(box B, cell s, cell t) {
  int sw = lsw(B);
  kk k00 = { 0, 0 };
  cell s1 = ffr(B, k00, sw, s), t1 = ffr(B, k00, sw, t);
  path *P = ( (s1.y <= t1.y) ? nCan(fU(B, sw), fV(B, sw), s1, t1) : prev(nCan(fU(B, sw), fV(B, sw), t1, s1)) );
  return pfto(P, B, k00, sw);
}

// ---------------------------------------------------------------------------
// Every box (NarrowMain.lean, FullMain.lean)

static path *stgAny(box B, cell s, cell t) {
  if ( (4 * B.w <= 9 * B.h) && (4 * B.h <= 9 * B.w) ) { return stgPath(B, s, t); }
  if (20 <= imin(B.w, B.h)) {
    path *P = longPath(B, s, t);
    return ( P ? P : pnew(0) );
  }
  return narrowPath(B, s, t);
}

static path *stgFull(box B, cell s, cell t) {
  return ( ((4 <= B.w) && (4 <= B.h)) ? stgAny(B, s, t) : ipsBox(B, s, t) );
}

static int *finish(path *P, int *len) {
  int *out = (int *)malloc(sizeof(int) * (size_t)(2 * P->n + 2));
  for (int i = 0; i < P->n; i++) { out[2 * i] = P->c[i].x; out[2 * i + 1] = P->c[i].y; }
  *len = P->n;
  return out;
}

int *stg_full(int w, int h, int sx, int sy, int tx, int ty, int *len) {
  amark_t m = amark();
  int *out = finish(stgFull(boxO(w, h), C(sx, sy), C(tx, ty)), len);
  arelease(m);
  return out;
}

int *stgilbert(int w, int h, int sx, int sy, int tx, int ty, int *len) {
  *len = 0;
  if ( (w <= 0) || (h <= 0) || (sx < 0) || (sy < 0) || (tx < 0) || (ty < 0) ||
       !( (sx < w) && (sy < h) && (tx < w) && (ty < h) ) || ((sx == tx) && (sy == ty)) ||
       !stg_acceptable(w, h, sx, sy, tx, ty) ) {
    return (int *)malloc(sizeof(int) * 2);
  }
  return stg_full(w, h, sx, sy, tx, ty, len);
}
