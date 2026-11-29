// SPDX-License-Identifier: CC0-1.0
//
// The Gilbert curve, generate2d of https://github.com/jakubcerveny/gilbert
// (gilbert2d.py), ported to JS for the corner-endpoint comparison. Python's
// floor division becomes Math.floor.
//
"use strict";

function sgn(v) { return ( (v > 0) ? 1 : ( (v < 0) ? -1 : 0 ) ); }

function generate2d(x, y, ax, ay, bx, by, out) {
  var w   = Math.abs(ax + ay),
      h   = Math.abs(bx + by),
      dax = sgn(ax), day = sgn(ay),
      dbx = sgn(bx), dby = sgn(by),
      i;

  if (h === 1) {
    for (i = 0; i < w; i++) { out.push([x, y]); x += dax; y += day; }
    return out;
  }
  if (w === 1) {
    for (i = 0; i < h; i++) { out.push([x, y]); x += dbx; y += dby; }
    return out;
  }

  var ax2 = Math.floor(ax / 2), ay2 = Math.floor(ay / 2),
      bx2 = Math.floor(bx / 2), by2 = Math.floor(by / 2),
      w2  = Math.abs(ax2 + ay2),
      h2  = Math.abs(bx2 + by2);

  if ((2 * w) > (3 * h)) {
    if ( ((w2 % 2) === 1) && (w > 2) ) { ax2 += dax; ay2 += day; }
    generate2d(x, y, ax2, ay2, bx, by, out);
    generate2d(x + ax2, y + ay2, ax - ax2, ay - ay2, bx, by, out);
  }
  else {
    if ( ((h2 % 2) === 1) && (h > 2) ) { bx2 += dbx; by2 += dby; }
    generate2d(x, y, bx2, by2, ax2, ay2, out);
    generate2d(x + bx2, y + by2, ax, ay, bx - bx2, by - by2, out);
    generate2d(x + (ax - dax) + (bx2 - dbx), y + (ay - day) + (by2 - dby),
               -bx2, -by2, -(ax - ax2), -(ay - ay2), out);
  }
  return out;
}

module.exports = { generate2d: generate2d };
