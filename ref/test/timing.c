// SPDX-License-Identifier: CC0-1.0
// timing.c: time stgilbert (C) on large boxes, random acceptable ends;
// checks each path with coverB.  usage: timing WxH,WxH,... N
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "../c/stgfull.h"

static unsigned long seed = 5;
static int rnd(int n) { seed = (seed * 1103515245UL + 12345UL) % 2147483648UL; return (int)((seed >> 16) % (unsigned long)n); }

static int valid(int w, int h, int sx, int sy, int tx, int ty, int *P, int n) {
  if ( (n != w * h) || (P[0] != sx) || (P[1] != sy) || (P[2 * n - 2] != tx) || (P[2 * n - 1] != ty) ) { return 0; }
  char *seen = calloc((size_t)(w * h), 1);
  int ok = 1;
  for (int i = 0; (i < n) && ok; i++) {
    int x = P[2 * i], y = P[2 * i + 1];
    if ( (x < 0) || (y < 0) || (x >= w) || (y >= h) || seen[y * w + x] ) { ok = 0; break; }
    seen[y * w + x] = 1;
    if (i > 0) { int d = abs(x - P[2 * i - 2]) + abs(y - P[2 * i - 1]); if (d != 1) { ok = 0; } }
  }
  free(seen);
  return ok;
}

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: timing WxH,... N\n"); return 1; }
  setvbuf(stdout, NULL, _IOLBF, 0);
  int per = atoi(argv[2]);
  char *tok = strtok(argv[1], ",");
  while (tok) {
    int w, h;
    sscanf(tok, "%dx%d", &w, &h);
    double tot = 0, worst = 0;
    int k = 0, bad = 0;
    while (k < per) {
      int sx = rnd(w), sy = rnd(h), tx = rnd(w), ty = rnd(h);
      if ( ((sx == tx) && (sy == ty)) || !stg_acceptable(w, h, sx, sy, tx, ty) ) { continue; }
      clock_t t0 = clock();
      int n;
      int *P = stgilbert(w, h, sx, sy, tx, ty, &n);
      double dt = (double)(clock() - t0) / CLOCKS_PER_SEC * 1000.0;
      if (!valid(w, h, sx, sy, tx, ty, P, n)) { bad++; }
      free(P);
      tot += dt; if (dt > worst) { worst = dt; }
      k++;
    }
    printf("%dx%d mean ms %.1f worst %.1f bad %d\n", w, h, tot / per, worst, bad);
    tok = strtok(NULL, ",");
  }
  return 0;
}
