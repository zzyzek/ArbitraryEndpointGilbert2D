// SPDX-License-Identifier: CC0-1.0
// measure.c: longest straight run (cells) and largest dilation
// |x - y|^2 / |S| (squared Euclidean distance of the ends of a segment S
// over its number of cells) of stgilbert paths, random acceptable ends.
// usage: measure WxH,... N SEED
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../c/stgfull.h"

static unsigned long seed = 1;
static int rnd(int n) { seed = (seed * 1103515245UL + 12345UL) % 2147483648UL; return (int)((seed >> 16) % (unsigned long)n); }

int main(int argc, char **argv) {
  if (argc != 4) { fprintf(stderr, "usage: measure WxH,... N SEED\n"); return 1; }
  setvbuf(stdout, NULL, _IOLBF, 0);
  int per = atoi(argv[2]);
  seed = (unsigned long)atol(argv[3]);
  char *tok = strtok(argv[1], ",");
  while (tok) {
    int w, h;
    sscanf(tok, "%dx%d", &w, &h);
    int maxrun = 0, k = 0;
    double maxdil = 0;
    int wsx = 0, wsy = 0, wtx = 0, wty = 0;
    while (k < per) {
      int sx = rnd(w), sy = rnd(h), tx = rnd(w), ty = rnd(h);
      if ( ((sx == tx) && (sy == ty)) || !stg_acceptable(w, h, sx, sy, tx, ty) ) { continue; }
      int n;
      int *P = stgilbert(w, h, sx, sy, tx, ty, &n);
      // runs: maximal blocks of equal moves
      int run = 1, best = 1;
      for (int i = 2; i < n; i++) {
        int d1x = P[2 * i] - P[2 * i - 2], d1y = P[2 * i + 1] - P[2 * i - 1];
        int d0x = P[2 * i - 2] - P[2 * i - 4], d0y = P[2 * i - 1] - P[2 * i - 3];
        run = ( ((d1x == d0x) && (d1y == d0y)) ? run + 1 : 1 );
        if (run > best) { best = run; }
      }
      if (best + 1 > maxrun) { maxrun = best + 1; }
      for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
          double dx = P[2 * j] - P[2 * i], dy = P[2 * j + 1] - P[2 * i + 1];
          double r = (dx * dx + dy * dy) / (double)(j - i + 1);
          if (r > maxdil) { maxdil = r; wsx = sx; wsy = sy; wtx = tx; wty = ty; }
        }
      }
      free(P);
      k++;
    }
    int u = ( (w < h) ? w : h );
    printf("%dx%d paths %d maxrun %d maxdil %.2f maxdil/(1+aspect) %.2f worst ends (%d,%d)-(%d,%d)\n",
           w, h, per, maxrun, maxdil, maxdil * u / (double)(w + h), wsx, wsy, wtx, wty);
    tok = strtok(NULL, ",");
  }
  return 0;
}
