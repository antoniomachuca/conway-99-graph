#!/bin/bash
# Solve one CNF with CaDiCaL + DRAT, then check with drat-trim. Usage: run_one.sh NAME SECONDS
set -u
N="$1"; S="$2"; D="$(cd "$(dirname "$0")" && pwd)"
T=~/conway_kit/tools
log() { echo "$(date +%FT%T) $*" >> "$D/status.log"; }
log "START $N limit=${S}s cnf_sha256=$(sha256sum "$D/$N.cnf" | cut -d" " -f1)"
/usr/bin/time -v -o "$D/$N.solve.time" timeout "$S" "$T/cadical/build/cadical" "$D/$N.cnf" "$D/$N.drat" > "$D/$N.solver.log" 2>&1
rc=$?
st=$(grep -E "^s " "$D/$N.solver.log" | tail -1)
log "SOLVED $N rc=$rc ${st:-s UNKNOWN}"
if [ "$st" = "s UNSATISFIABLE" ]; then
  log "DRAT $N bytes=$(stat -c %s "$D/$N.drat") sha256=$(sha256sum "$D/$N.drat" | cut -d" " -f1)"
  /usr/bin/time -v -o "$D/$N.check.time" timeout $((S * 4)) "$T/drat-trim/drat-trim" "$D/$N.cnf" "$D/$N.drat" -t $((S * 4)) -c "$D/$N.core.cnf" > "$D/$N.check.log" 2>&1
  ck=$(tr -d "\r" < "$D/$N.check.log" | grep -E "^s " | tail -1)
  log "CHECKED $N ${ck:-no verdict} core_clauses=$(head -1 "$D/$N.core.cnf" 2>/dev/null | cut -d" " -f4)"
fi
