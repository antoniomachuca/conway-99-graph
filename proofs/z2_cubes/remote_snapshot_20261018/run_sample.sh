#!/bin/bash
# Timing sample: one level-1 cube and six of its level-2 children, 3 h each, in parallel.
cd "$(dirname "$0")"
for N in A1_002 A2_0002 A2_0009 A2_0016 A2_0023 A2_0030 A2_0037; do
  nice -n 5 ./run_one.sh "$N" 10800 &
done
wait
echo "$(date +%FT%T) SAMPLE DONE" >> status.log
