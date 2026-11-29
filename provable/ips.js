// SPDX-License-Identifier: CC0-1.0
//
// ips.js
//
// IPS acceptability of a one-path job: a Hamiltonian path from s to t in a
// width x height grid exists iff acceptable(width, height, s, t). Ported line
// by line from the Lean definitions, which are the reference:
//
//   ~/git/github/zzyzek/R2K2ZZN/proof/GridHam/Coloring.lean:177  ColorCompatible
//   ~/git/github/zzyzek/R2K2ZZN/proof/GridHam/Forbidden.lean:39  ForbiddenCase1
//   ~/git/github/zzyzek/R2K2ZZN/proof/GridHam/Forbidden.lean:51  ForbiddenCase2
//   ~/git/github/zzyzek/R2K2ZZN/proof/GridHam/Forbidden.lean:60  ForbiddenCase3
//   ~/git/github/zzyzek/R2K2ZZN/proof/GridHam/Forbidden.lean:77  IsForbidden
//   ~/git/github/zzyzek/R2K2ZZN/proof/GridHam/Forbidden.lean:85  IsAcceptable
//
// Cells are [x, y], 0 <= x < width, 0 <= y < height. The Lean statement
// assumes s != t (ips_characterization, hst); s = t is accepted only for a
// single cell.
//
"use strict";

function parity(v) { return ((v[0] + v[1]) % 2); }
function same(a, b) { return ( (a[0] === b[0]) && (a[1] === b[1]) ); }

function color_compatible(width, height, s, t) {
  if (((width * height) % 2) === 1) { return ( (parity(s) === 0) && (parity(t) === 0) ); }
  return (parity(s) !== parity(t));
}

function is_corner(width, height, v) {
  return ( same(v, [0, 0]) || same(v, [width - 1, 0]) ||
           same(v, [0, height - 1]) || same(v, [width - 1, height - 1]) );
}

function forbidden1(width, height, s, t) {
  var isW   = (width === 1),
      bound = ( isW ? height : width ),
      far   = ( isW ? [0, bound - 1] : [bound - 1, 0] );

  return !( (same(s, [0, 0]) && same(t, far)) || (same(s, far) && same(t, [0, 0])) );
}

function forbidden2(width, height, s, t) {
  return ( (!is_corner(width, height, s)) && (!is_corner(width, height, t)) &&
           ( ((width === 2) && (s[1] === t[1])) || ((height === 2) && (s[0] === t[0])) ) );
}

// Lean subtracts in N (truncating); the branches below only subtract the
// smaller from the larger, so plain subtraction agrees.
//
function forbidden3(width, height, s, t) {
  var isW      = (width === 3),
      oppDim   = ( isW ? height : width ),
      c0       = ( isW ? s[1] : s[0] ),
      c1       = ( isW ? t[1] : t[0] ),
      oppCoord = ( isW ? s[0] : s[1] ),
      greater  = (c1 < c0),
      distance = ( greater ? (c0 - c1) : (c1 - c0) ),
      distSat  = ( (oppCoord === 1) ? (distance > 0) : (distance > 1) );

  return ( ((oppDim % 2) === 0) &&
           (parity(s) !== parity(t)) &&
           distSat &&
           ( (greater && (parity(s) !== 1)) || ((!greater) && (parity(s) !== 0)) ) );
}

function is_forbidden(width, height, s, t) {
  if      ( (width === 1) || (height === 1) ) { return forbidden1(width, height, s, t); }
  else if ( (width === 2) || (height === 2) ) { return forbidden2(width, height, s, t); }
  else if ( (width === 3) || (height === 3) ) { return forbidden3(width, height, s, t); }
  return false;
}

function acceptable(width, height, s, t) {
  if (same(s, t)) { return ((width * height) === 1); }
  return ( color_compatible(width, height, s, t) && (!is_forbidden(width, height, s, t)) );
}

module.exports = { acceptable: acceptable, color_compatible: color_compatible };
