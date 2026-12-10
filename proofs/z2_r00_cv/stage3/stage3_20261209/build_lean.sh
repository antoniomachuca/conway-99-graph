#!/usr/bin/env bash
# Sequential, memory-bounded native build of the Stage 3 targets (one target per lake build).
set -uo pipefail
export PATH=$HOME/.elan/bin:$PATH
R=$HOME/conway_kit/conway99_stage3
L=$HOME/conway_kit/stage3_20261209/logs/build
mkdir -p $L
ST=$HOME/conway_kit/stage3_20261209/logs/build_status.tsv
printf "ts\tpkg\ttarget\trc\twall_s\tmaxrss_kb\n" > $ST
bt() { # pkg target
  local pkg=$1 tgt=$2 dir=$R; [ "$pkg" = lattice ] && dir=$R/ConwayLattice
  local t0=$(date +%s)
  ( cd $dir && /usr/bin/time -v -o $L/$tgt.time nice -n 10 lake build "$tgt" > $L/$tgt.log 2>&1 )
  local rc=$?; local t1=$(date +%s)
  local rss=$(awk -F: "/Maximum resident/{gsub(/ /,\"\",\$2);print \$2}" $L/$tgt.time)
  printf "%s\t%s\t%s\t%s\t%s\t%s\n" "$(date -u +%FT%TZ)" $pkg $tgt $rc $((t1-t0)) "$rss" >> $ST
  if [ $rc -ne 0 ]; then echo "BUILD_FAIL $tgt rc=$rc" >> $ST; exit $rc; fi
}
for t in Conway.R00CVQuotient Conway.R00CVReduce Conway.Z2R00Hook; do bt root $t; done
for n in 00 01 02 04 05 06 07 08 09 10 11 12 13 14 15 16 17 18 19 20 21 23 24 27 28 29 30 32; do bt root Conway.Z7Root${n}Close; done
for t in Conway.Z7FinalClosure Conway.GrandClassification Conway.Z11Kernel.E0 Conway.Z11KernelHit; do bt root $t; done
for t in ConwayLattice.R00CVArith ConwayLattice.R00CVCert ConwayLattice.R00CVQuadIndex ConwayLattice.R00CVSchurBridge ConwayLattice.HilbertReciprocityW15Corank2 ConwayLattice.GrandClassificationOrder11 ConwayLattice.R00GrandHook; do bt lattice $t; done
echo ALL_BUILDS_DONE >> $ST
