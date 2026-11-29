// SPDX-License-Identifier: CC0-1.0
// Dedicated to the public domain under CC0 1.0 Universal.
//
// stgfull_tables.h: the stored tables (rows sorted by outer key, then inner
// key; move words are base-4 digit strings, least significant first).

#ifndef STGFULL_TABLES_H
#define STGFULL_TABLES_H

typedef struct {
  int k1, k2;
  int f[4];
  const char *w1, *w2;
} trow;

typedef struct {
  int k1, k2;
  int n;
  const unsigned char *cells;
} prow;

extern const trow tab1_rows[], tab2_rows[], tabG_rows[], tabT_rows[], tabZo_rows[], tabZs_rows[], tabW_rows[];
extern const int tab1_n, tab2_n, tabG_n, tabT_n, tabZo_n, tabZs_n, tabW_n;
extern const prow prime_rows[];
extern const int prime_n;

#endif
