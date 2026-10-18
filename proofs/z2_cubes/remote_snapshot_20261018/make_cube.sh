#!/bin/bash
# Build cube CNF NAME.cnf = Z2_c2_s2.cnf + one unit clause per literal of line LINE of CUBEFILE.
# Usage: make_cube.sh CUBEFILE LINE NAME
set -eu
F="$1"; L="$2"; N="$3"; D="$(cd "$(dirname "$0")" && pwd)"
lits=$(sed -n "${L}p" "$D/$F")
n=$(echo $lits | wc -w)
read -r p c V C < <(head -1 "$D/Z2_c2_s2.cnf")
{ echo "p cnf $V $((C + n))"; tail -n +2 "$D/Z2_c2_s2.cnf"; for x in $lits; do echo "$x 0"; done; } > "$D/$N.cnf"
echo "$(date +%FT%T) MAKE $N from $F line $L ($n units) base_sha256=$(sha256sum "$D/Z2_c2_s2.cnf" | cut -d" " -f1) cube=[$lits]" >> "$D/status.log"
