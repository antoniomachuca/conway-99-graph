# m3_sizing_variant: the project-root copy of `scripts/z2_custom_search/`

These files are the copy of the custom quotient search prototype (note 45) that sat in the
project root. Commit 99e186c (2026-11-12) committed that copy to `feat/aut-trivial-reduction`.
The copy in the parent directory came from the `.worktrees/hz2-cubes` worktree (commit 5a17351,
2026-11-05). The two copies were saved on 2026-11-01 (root 00:07–00:28, worktree 03:11–03:50)
and diverged after that:

| Feature | Parent directory (worktree copy) | This directory (root copy) |
|---|---|---|
| Audit fixes cited in note 45 §1: `--fixed-prefix`, `--mode check`, `verify_row_pruning`, the suffix-check fix | yes | no |
| Milestone-3 tree-node sizing: `tree_nodes_estimate`, median, termination counts, per-depth branching factors (`ProbeWalkResult`) | no | yes |

The parent directory is the canonical copy, as note 45 states. This copy is kept because note 45
§5.2 reports tree-node Knuth estimates (3.01e23 nodes mean, 1.31e23 median), and only this copy
computes tree-node estimates. It was kept when PR #20 merged `feat/aut-trivial-reduction`
(2026-11-20), whose add/add conflicts on these five files were resolved in favour of the
worktree copy. The `Makefile` is the same in both copies.

Status: **EXPLORED**, like every result of note 45. Nothing here certifies anything.
