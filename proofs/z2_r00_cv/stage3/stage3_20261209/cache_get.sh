#!/usr/bin/env bash
set -euxo pipefail
export PATH=$HOME/.elan/bin:$PATH
date -u
cd $HOME/conway_kit/conway99_stage3/ConwayLattice
cat lake-manifest.json | head -30
lake exe cache get
date -u
echo CACHE_DONE
