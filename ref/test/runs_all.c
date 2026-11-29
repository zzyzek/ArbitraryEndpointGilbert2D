// Longest straight run (cells) of stgilbert paths: all ordered acceptable end
// pairs on small boxes, random pairs on narrow long boxes.
// usage: runs_all small | runs_all narrow N SEED
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../c/stgfull.h"

static unsigned long seed = 1;
static int rnd(int n) { seed = (seed * 1103515245UL + 12345UL) % 2147483648UL; return (int)((seed >> 16) % (unsigned long)n); }

static int maxrun(int *P, int n) {
  int run = 1, best = 1;
  for (int i = 2; i < n; i++) {
    int d1x = P[2 * i] - P[2 * i - 2], d1y = P[2 * i + 1] - P[2 * i - 1];
    int d0x = P[2 * i - 2] - P[2 * i - 4], d0y = P[2 * i - 1] - P[2 * i - 3];
    run = ( ((d1x == d0x) && (d1y == d0y)) ? run + 1 : 1 );
    if (run > best) { best = run; }
  }
  return best + 1;
}

static void one(int w, int h, int sx, int sy, int tx, int ty, int *best, int *ends) {
  int n;
  int *P = stgilbert(w, h, sx, sy, tx, ty, &n);
  if (n != w * h) { printf("BAD %dx%d (%d,%d)-(%d,%d) n=%d\n", w, h, sx, sy, tx, ty, n); }
  int r = maxrun(P, n);
  if (r > *best) { *best = r; ends[0] = sx; ends[1] = sy; ends[2] = tx; ends[3] = ty; }
  free(P);
}

int main(int argc, char **argv) {
  setvbuf(stdout, NULL, _IOLBF, 0);
  if ((argc == 2) && (strcmp(argv[1], "small") == 0)) {
    for (int w = 4; w <= 42; w++) {
      for (int h = 4; h <= 42; h++) {
        if ( ((w < 20) || (h < 20)) && (4 * w <= 9 * h) && (4 * h <= 9 * w) ) {
          int best = 0, ends[4] = {0, 0, 0, 0};
          long cnt = 0;
          for (int s = 0; s < w * h; s++) {
            for (int t = 0; t < w * h; t++) {
              if (s == t) { continue; }
              int sx = s % w, sy = s / w, tx = t % w, ty = t / w;
              if (!stg_acceptable(w, h, sx, sy, tx, ty)) { continue; }
              one(w, h, sx, sy, tx, ty, &best, ends);
              cnt++;
            }
          }
          printf("%dx%d pairs %ld maxrun %d ends (%d,%d)-(%d,%d)\n", w, h, cnt, best, ends[0], ends[1], ends[2], ends[3]);
        }
      }
    }
    return 0;
  }
  if ((argc == 4) && (strcmp(argv[1], "narrow") == 0)) {
    int per = atoi(argv[2]);
    seed = (unsigned long)atol(argv[3]);
    for (int u = 4; u <= 19; u++) {
      int Vs[] = {(9 * u) / 4 + 1, 3 * u, 5 * u, 80, 200};
      for (int k = 0; k < 5; k++) {
        int V = Vs[k];
        if (4 * V <= 9 * u) { continue; }
        int best = 0, ends[4] = {0, 0, 0, 0}, c = 0;
        while (c < per) {
          int sx = rnd(u), sy = rnd(V), tx = rnd(u), ty = rnd(V);
          if ( ((sx == tx) && (sy == ty)) || !stg_acceptable(u, V, sx, sy, tx, ty) ) { continue; }
          one(u, V, sx, sy, tx, ty, &best, ends);
          c++;
        }
        printf("%dx%d random %d maxrun %d ends (%d,%d)-(%d,%d)\n", u, V, per, best, ends[0], ends[1], ends[2], ends[3]);
      }
    }
    return 0;
  }
  fprintf(stderr, "usage: runs_all small | runs_all narrow N SEED\n");
  return 1;
}
