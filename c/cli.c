// SPDX-License-Identifier: CC0-1.0
//
// cli.c, the stgilbert command line.
//
//   ./stgilbert w h sx sy tx ty     prints the path, one "x y" per line
//   ./stgilbert < instances.txt     one "w h sx sy tx ty" per line; prints
//                                   "ok <cells> <diagonals> <fnv1a hash>"
//                                   (plus " fallback" if the whole-rectangle
//                                   exact solvers were used), or
//                                   "<status>: <reason>". Same format as
//                                   tests/batch.js.
//

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

#include "stgilbert.h"

static const char *status_name(int st) {
  return ( (st == STG_INFEASIBLE) ? "infeasible" : ( (st == STG_ERROR) ? "error" : "ok" ) );
}

// One batch line: status, and for a path its length, diagonal count and an
// FNV-1a hash of its "x y\n" lines (for comparing implementations).
//
static void batch_one(int w, int h, int sx, int sy, int tx, int ty) {
  stg_result res;
  uint32_t   hsh   = 2166136261u;
  char       buf[64];
  long       i;
  int        ndiag = 0, k, len;

  if (stgilbert(w, h, sx, sy, tx, ty, &res) != STG_OK) {
    printf("%s: %s\n", status_name(res.status), res.reason);
    return;
  }

  for (i = 0; i < res.n; i++) {
    if ( (i > 0) &&
         (abs(res.path[i].x - res.path[i - 1].x) == 1) &&
         (abs(res.path[i].y - res.path[i - 1].y) == 1) ) {
      ndiag++;
    }
    len = snprintf(buf, sizeof(buf), "%d %d\n", res.path[i].x, res.path[i].y);
    for (k = 0; k < len; k++) { hsh = (hsh ^ (unsigned char)buf[k]) * 16777619u; }
  }
  printf("ok %ld %d %08x%s\n", res.n, ndiag, hsh, ( res.fallback ? " fallback" : "" ));
  stg_result_free(&res);
}

int main(int argc, char **argv) {
  stg_result res;
  int        v[6], i;
  char       line[256];

  if (argc == 7) {
    for (i = 0; i < 6; i++) { v[i] = atoi(argv[i + 1]); }
    if (stgilbert(v[0], v[1], v[2], v[3], v[4], v[5], &res) != STG_OK) {
      fprintf(stderr, "%s: %s\n", status_name(res.status), res.reason);
      return 2;
    }
    for (i = 0; i < res.n; i++) { printf("%d %d\n", res.path[i].x, res.path[i].y); }
    stg_result_free(&res);
    return 0;
  }
  if (argc != 1) {
    fprintf(stderr, "usage: %s w h sx sy tx ty\n", argv[0]);
    fprintf(stderr, "   or: %s < instances.txt\n", argv[0]);
    return 1;
  }

  while (fgets(line, sizeof(line), stdin)) {
    if (sscanf(line, "%d %d %d %d %d %d", &v[0], &v[1], &v[2], &v[3], &v[4], &v[5]) != 6) { continue; }
    batch_one(v[0], v[1], v[2], v[3], v[4], v[5]);
    fflush(stdout);
  }
  return 0;
}
