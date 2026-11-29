// SPDX-License-Identifier: CC0-1.0
// vectors.c: compare stg_full against Lean output (lines
// "w h sx sy tx ty len hash", see lean/test/Vectors.lean).
#include <stdio.h>
#include <stdlib.h>
#include "stgfull.h"

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: vectors FILE\n"); return 1; }
  FILE *f = fopen(argv[1], "r");
  if (!f) { perror(argv[1]); return 1; }
  long w, h, sx, sy, tx, ty, len, hash, ok = 0, bad = 0;
  while (fscanf(f, "%ld %ld %ld %ld %ld %ld %ld %ld", &w, &h, &sx, &sy, &tx, &ty, &len, &hash) == 8) {
    int n;
    int *P = stg_full((int)w, (int)h, (int)sx, (int)sy, (int)tx, (int)ty, &n);
    long long hh = 0;
    for (int i = 0; i < n; i++) { hh = (hh * 1000003 + 65536LL * P[2 * i] + P[2 * i + 1]) % 1000000007LL; }
    free(P);
    if ( (n == len) && (hh == hash) ) { ok++; }
    else { bad++; if (bad <= 10) { printf("DIFF %ld %ld %ld %ld %ld %ld lean %ld %ld c %d %lld\n", w, h, sx, sy, tx, ty, len, hash, n, hh); } }
  }
  printf("match %ld diff %ld\n", ok, bad);
  return 0;
}
