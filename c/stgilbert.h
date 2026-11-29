// SPDX-License-Identifier: CC0-1.0
//
// stgilbert.h
//
// The st-Gilbert curve: a generalized Hilbert ("Gilbert") curve on a w x h
// rectangle from any cell s to any cell t. C port of js/stgilbert.js, with
// the same paths. See stgilbert.c for the method.
//
//   stg_result res;
//   if (stgilbert(64, 48, 5, 7, 40, 30, &res) == STG_OK) {
//     ... res.path[0 .. res.n-1] ...
//   }
//   stg_result_free(&res);
//

#ifndef STGILBERT_H
#define STGILBERT_H

#ifdef __cplusplus
extern "C" {
#endif

typedef struct { int x, y; } stg_pt;

// status:       STG_OK, STG_INFEASIBLE (always proven) or STG_ERROR
// reason:       explanation when not STG_OK (static string)
// path, n:      the path from s to t (when STG_OK); free with stg_result_free
// calls, ...:   work counters; fallback is 1 if the whole-rectangle exact
//               solvers produced the path
//
typedef struct {
  int         status;
  const char *reason;
  stg_pt     *path;
  long        n;
  long        calls;
  int         zzn_calls, exact_calls, budget_hit, fallback;
} stg_result;

enum { STG_OK = 0, STG_INFEASIBLE = 1, STG_ERROR = 2 };

// Fill res with the curve from (sx,sy) to (tx,ty) on the w x h rectangle and
// return res->status.
//
int  stgilbert(int w, int h, int sx, int sy, int tx, int ty, stg_result *res);

void stg_result_free(stg_result *res);

#ifdef __cplusplus
}
#endif

#endif
