#!/bin/bash
# Worker pool over the lines of a cube file.  Usage: run_queue.sh CUBEFILE PREFIX SECONDS WORKERS
# Each cube CNF (base + units) is built, solved with CaDiCaL + DRAT and checked with drat-trim
# (run_one.sh).  After a verified refutation the cube CNF is deleted (it is rebuilt from the base
# and the cube line; its sha256 is in status.log); DRAT, core and logs are kept.
# Stops taking new cubes while queue.pause exists.
set -u
F="$1"; P="$2"; S="$3"; W="$4"; D="$(cd "$(dirname "$0")" && pwd)"
cd "$D"
total=$(grep -c "" "$F")
worker() {
  while true; do
    [ -e queue.pause ] && break
    l=$(flock queue.lock bash -c "n=\$(cat next.$P 2>/dev/null || echo 1); echo \$((n + 1)) > next.$P; echo \$n")
    [ "$l" -gt "$total" ] && break
    N="${P}_$(printf %04d "$l")"
    grep -q "CHECKED $N s VERIFIED" status.log 2>/dev/null && continue
    ./make_cube.sh "$F" "$l" "$N"
    nice -n 5 ./run_one.sh "$N" "$S"
    grep -q "CHECKED $N s VERIFIED" status.log && rm -f "$N.cnf"
  done
}
for i in $(seq "$W"); do worker & done
wait
echo "$(date +%FT%T) QUEUE $P finished or paused" >> status.log
