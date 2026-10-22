# Provenance of the srg(243, 22, 1, 2) control graphs

These files are unmodified copies of files from the repository below.

- Source: https://github.com/amazing-source/strongly-regular-graphs-research
- Path in the source: `results/srg243_family/`
- Commit: `a4237a90e77e285a6f6dd44edeab9d788440fc63` (2026-10-11T21:20:01Z)
- Zenodo record: doi:10.5281/zenodo.23305123 (v1.0), all versions doi:10.5281/zenodo.23305122
- Author: Dilan Djematene (ORCID 0009-0009-2947-7746)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (source `LICENSE.md`; the exception there covers only
  `data/brouwer/`, which is not copied here)
- Changes made: none. The files are byte-identical to the source; see the sha256 values.
- Retrieved: 2026-10-22, with `gh api repos/amazing-source/strongly-regular-graphs-research/contents/<path>`.

Status of the data: not refereed. The source repository describes the graphs as "computational results of
October 2026, awaiting independent mathematical review and a check of novelty". This project uses them only
as positive controls. `scripts/z2_nontwin_controls.py` checks the srg parameters and every property it
uses directly from the edge lists. The automorphism generators are used only to choose one vertex per
orbit, and each generator is checked to be an automorphism before it is used.

| file | sha256 | content |
|---|---|---|
| `bvls243.edges` | `bc15b2e9607a7e791dcd411a7489fbfa1635cfa020412b0eb9bc1d6a85dc5e29` | Berlekamp–van Lint–Seidel graph |
| `twin243.edges` | `7796454a050e96130cef18c2ef260ccf5c657d2afcf49e26f6d2306cf530886f` | Γ′ of `papers/srg243_second` (same bytes as `anc/srg243_new.edges`) |
| `gamma3_aut864.edges` | `99d82832ff2f114ab6cf8232ab9d609a111f2421599ad5dc59c1df6cca96ffe2` | Γ₃ |
| `gamma3_aut864.autgens` | `db8246e6ed5a9faa43dab0851d648c44e4a9c85f32fd4dfb8860b3cd3c794158` | 6 automorphisms of Γ₃ (images of 0..242) |
| `gamma4_aut3888.edges` | `ae530a319df0338d0d48e7ca993b25b9ccbbaa57133fe46251cfd19765dbd37e` | Γ₄ |
| `gamma4_aut3888.autgens` | `143de59e48cae1e20024937a01f0c269d802be3805a6dc34e70aa20022b5121f` | automorphisms of Γ₄ (images of 0..242) |

Edge-list format: one edge `u v` per line, vertices 0..242, 2673 lines.

The directory is untracked. To rebuild it, fetch each file from the commit above and compare
`shasum -a 256 data/controls/*` with the table.
