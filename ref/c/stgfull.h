// SPDX-License-Identifier: CC0-1.0
// Dedicated to the public domain under CC0 1.0 Universal.
//
// stgfull.h: the st-Gilbert path of the Lean development (stgFull).

#ifndef STGFULL_H
#define STGFULL_H

// The st-Gilbert path of the w x h grid from (sx, sy) to (tx, ty): a malloc'd
// array of 2 * len ints (x0, y0, x1, y1, ...); len = 0 when the problem has
// no Hamiltonian path. The caller frees the array.
int *stgilbert(int w, int h, int sx, int sy, int tx, int ty, int *len);

// `stgFull` itself, without the acceptability check (for tests).
int *stg_full(int w, int h, int sx, int sy, int tx, int ty, int *len);

// The problem has a Hamiltonian path (Itai, Papadimitriou, Szwarcfiter).
int stg_acceptable(int w, int h, int sx, int sy, int tx, int ty);

#endif
