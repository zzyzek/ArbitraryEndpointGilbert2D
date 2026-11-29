// SPDX-License-Identifier: CC0-1.0
// cli.c: stgfull w h sx sy tx ty   prints the path, one "x y" per line.
#include <stdio.h>
#include <stdlib.h>
#include "stgfull.h"

int main(int argc, char **argv) {
  if (argc != 7) { fprintf(stderr, "usage: stgfull w h sx sy tx ty\n"); return 1; }
  int a[6];
  for (int i = 0; i < 6; i++) { a[i] = atoi(argv[i + 1]); }
  int n;
  int *P = stgilbert(a[0], a[1], a[2], a[3], a[4], a[5], &n);
  for (int i = 0; i < n; i++) { printf("%d %d\n", P[2 * i], P[2 * i + 1]); }
  free(P);
  return 0;
}
