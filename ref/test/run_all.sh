#!/bin/sh
# SPDX-License-Identifier: CC0-1.0
# run_all.sh: check the three reference implementations against the stored
# Lean output (test/vectors/*.txt, made by lean/test/Vectors.lean and
# lean/test/Units.lean). Run from ref/.
set -e
make -s -C c
echo "C:";      ./c/vectors test/vectors/paths.txt;   ./c/units test/vectors/units.txt
echo "JS:";     node test/vectors.js check test/vectors/paths.txt; node test/units.js check test/vectors/units.txt
echo "Python:"; python3 -I test/vectors.py test/vectors/paths.txt; python3 -I test/units.py test/vectors/units.txt
