// SPDX-License-Identifier: CC0-1.0
// units.c: compare C parts against Lean output of lean/test/Units.lean.
// Includes stgfull.c to reach its static functions.
#include <stdio.h>
#include "stgfull.c"

static long long hashP(path *P) {
  long long h = 0;
  for (int i = 0; i < P->n; i++) { h = (h * 1000003 + 65536LL * P->c[i].x + P->c[i].y) % 1000000007LL; }
  return h;
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: units FILE\n"); return 1; }
  FILE *f = fopen(argv[1], "r");
  if (!f) { perror(argv[1]); return 1; }
  char line[512];
  long ok = 0, bad = 0, some = 0;
  while (fgets(line, sizeof line, f)) {
    int v[12], n = 0;
    char res[64] = "", mine[64];
    path *P = NULL;
    amark_t m = amark();
    if (line[0] == 'T') {
      if (sscanf(line + 2, "%d %d %d %d %d %d %d %d %d %d %d %d %n", &v[0], &v[1], &v[2], &v[3], &v[4], &v[5], &v[6], &v[7], &v[8], &v[9], &v[10], &v[11], &n) < 12) { continue; }
      kk k = { v[6], v[7] };
      P = tRun(v[0] + v[1] + 1, v[0], v[1], C(v[2], v[3]), C(v[4], v[5]), T_UTURN, k, v[8], v[9], v[10], 0, v[11]);
    }
    else if (line[0] == 'R') {
      if (sscanf(line + 2, "%d %d %d %d %d %d %n", &v[0], &v[1], &v[2], &v[3], &v[4], &v[5], &n) < 6) { continue; }
      P = ringCan(v[0] + v[1] + 1, v[0], v[1], C(v[2], v[3]), C(v[4], v[5]));
    }
    else { continue; }
    strncpy(res, line + 2 + n, sizeof res - 1);
    res[strcspn(res, "\n")] = 0;
    if (P) { snprintf(mine, sizeof mine, "%d %lld", P->n, hashP(P)); } else { snprintf(mine, sizeof mine, "none"); }
    arelease(m);
    if (strcmp(mine, res) == 0) { ok++; if (strcmp(res, "none") != 0) { some++; } }
    else { bad++; if (bad <= 10) { printf("DIFF %s c %s\n", line, mine); } }
  }
  printf("match %ld (paths %ld) diff %ld\n", ok, some, bad);
  return 0;
}
