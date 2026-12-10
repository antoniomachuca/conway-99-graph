#!/usr/bin/env bash
set -euxo pipefail
date -u
curl -sSfL https://elan.lean-lang.org/elan-init.sh -o /tmp/elan-init.sh
sha256sum /tmp/elan-init.sh
sh /tmp/elan-init.sh -y --default-toolchain leanprover/lean4:v4.33.1 --no-modify-path
export PATH=$HOME/.elan/bin:$PATH
lean --version
lake --version
curl -sSf https://sh.rustup.rs -o /tmp/rustup-init.sh
sha256sum /tmp/rustup-init.sh
sh /tmp/rustup-init.sh -y --no-modify-path --profile minimal
export PATH=$HOME/.cargo/bin:$PATH
rustc --version; cargo --version
GOV=$(curl -sSf "https://go.dev/VERSION?m=text" | head -1)
echo GO_VERSION=$GOV
mkdir -p $HOME/opt
curl -sSfL "https://go.dev/dl/${GOV}.linux-amd64.tar.gz" -o /tmp/go.tgz
sha256sum /tmp/go.tgz
rm -rf $HOME/opt/go && tar -C $HOME/opt -xzf /tmp/go.tgz
$HOME/opt/go/bin/go version
date -u
echo INSTALL_DONE
