#!/usr/bin/env bash
set -euxo pipefail
export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:$HOME/opt/go/bin:$HOME/go/bin:$PATH
T=$HOME/conway_kit/stage3_tools
date -u
cd $T/lean4export && git rev-parse HEAD && echo "leanprover/lean4:v4.33.1" > lean-toolchain && lake build lean4export && ls -l .lake/build/bin/lean4export
cd $T/comparator && git rev-parse HEAD && echo "leanprover/lean4:v4.33.1" > lean-toolchain && lake build comparator && ls -l .lake/build/bin/comparator
cd $T/comparator/.lake/packages/lean4export && git rev-parse HEAD && cat lean-toolchain
cd $T/nanoda_lib && git rev-parse HEAD && cargo build --release && ls -l target/release/nanoda_bin
cd $T/landrun && git rev-parse HEAD && go build -o $T/bin/landrun ./cmd/landrun && $T/bin/landrun --version || true
sha256sum $T/lean4export/.lake/build/bin/lean4export $T/comparator/.lake/build/bin/comparator $T/nanoda_lib/target/release/nanoda_bin $T/bin/landrun
date -u
echo TOOLS_DONE
