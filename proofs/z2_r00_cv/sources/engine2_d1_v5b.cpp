// Engine 2 (Phase 7 D1), version 4 (`engine2_d1_v4.cpp`, 2026-12-05).
// Single self-contained production candidate: clean-room merge of
//   - `scratch/r00_gemod7_opt_20261203/engine2_d1_v3.cpp` (exact quotient search
//     core: pure exact GMP/i128 arithmetic, ZERO floating-point, inline F_7
//     RREF equations, exact 7-adic Leg49 / Rank2_49 / Val7_Odd, pre-CD08 Lean
//     laws, sound line hierarchy, D1 symmetry/dynamic-triangle ordering), and
//   - `scratch/r00_round4_20261205/bench_r4.cpp` (Round-4 cuts, Note 82:
//     `Corank0_Sq` prime-to-lambda square test on M_sQ/M_sS/M_rS/M_rQ,
//     all-strata `Sylvester2_Mate` for q_{x,m} in {(0,0),(1,+1),(1,-1)},
//     exact __int128 fast path with GMP fallback, bit-for-bit carried mate
//     lists, lazy rS/rQ Bareiss), plus the new `--msS-exact-sq` cut
//     (M_sS exact perfect square at m=7, Note 82 section 4.1).
// The dead v3 search chain superseded by the r4 versions (check_child_proj,
// enumerate_rows, expand_node, dfs_fixed, dfs_d1, run_search, main) was removed
// so this file contains exactly the live production path.
//
// Cut status per AGENTS.md section 2: every search count produced by this
// engine is EXPLORED until an independent engine agrees (Engine 2 is a single
// implementation; no dual-engine parity has been run). The `Corank0_Sq` and
// `Sylvester2_Mate` identities are PROVED (classical) on `QuotientSystem Q S`
// in `ConwayLattice/ConwayLattice/Corank0SqBridge.lean` (Note 82). The M_sS
// exact perfect-square law is a paper argument PENDING in Lean (Track 1,
// `MsSExactSquare.lean`), which is why `--msS-exact-sq` defaults to OFF.
// Clean-room note: no `engine1*` source file was read while writing this file.
//
// v5 (Wave 6 Track 1): exact W15 Hasse-Minkowski pruning on the m=7 M_sS
// projector, derived from this v4 file by the deterministic patch chain
// `build_v5.py` (kept in this workdir as merge provenance; every patch is an
// exact-string replacement asserted to occur exactly once). New flags
// `--hasse-w15-p27` and `--hasse-w15-full` (both default OFF, so default v5 is
// bit-for-bit v4). The pruned conditions are the corank-0/1/2 embedding
// conditions of the rational class W15 proved (classical) in
// ConwayLattice/ConwayLattice/MsSHasseW15Bridge.lean (pivot15_hasW15Data,
// pivot14_hasW15Data); every search count produced with them enabled stays
// EXPLORED (single engine; no dual-engine parity has been run). The
// differential semantics were cross-checked against qf.py embed_ok by the
// Gate 0 harness in this workdir (gate0_qf_diff.log). No `engine1*` file was
// read while writing this file either.
#include <gmp.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using std::array;
using std::set;
using std::string;
using std::vector;

static uint64_t mix64(uint64_t h) {
    h += 0x9E3779B97F4A7C15ULL;
    h = (h ^ (h >> 30)) * 0xBF58476D1CE4E5B9ULL;
    h = (h ^ (h >> 27)) * 0x94D049BB133111EBULL;
    return h ^ (h >> 31);
}

static inline int iabs(int x) { return x < 0 ? -x : x; }

static inline int mod7(int x) {
    int r = x % 7;
    if (r < 0) r += 7;
    return r;
}

static inline int mod49(int64_t x) {
    int64_t r = x % 49;
    if (r < 0) r += 49;
    return (int)r;
}

static inline int mod343(int64_t x) {
    int64_t r = x % 343;
    if (r < 0) r += 343;
    return (int)r;
}

static const int kInv7[7] = {0, 1, 4, 5, 2, 3, 6};

static inline bool qr7(int d) { return d == 1 || d == 2 || d == 4; }

enum SearchMode {
    MODE_I = 1,
    MODE_II = 2,
    MODE_III = 3,
    MODE_D1 = 4
};

enum OrderMode {
    ORD_K3 = 0,
    ORD_R0R1 = 1,
    ORD_TRI = 2,
    ORD_D1 = 3
};

struct Stats {
    uint64_t raw = 0;
    uint64_t killed_laws = 0;
    uint64_t killed_f7 = 0;
    uint64_t killed_leg49 = 0;
    uint64_t killed_val7 = 0;
    uint64_t killed_cd = 0;
    uint64_t killed_ker = 0;
    uint64_t accepted = 0;
    uint64_t bareiss_calls = 0;
    uint64_t bareiss_parents = 0;
    uint64_t adjugate_checks = 0;
    uint64_t max_bits = 0;
};

static Stats gstat;
static int64_t g_node_cap = -1;
static uint64_t g_nodes_total = 0;
static bool g_verify_r13 = false;
static bool g_use_r11_rref = true;
static uint64_t g_verify_r13_calls = 0;

static inline void note_bits(const mpz_t z) {
    if (mpz_sgn(z) == 0) return;
    size_t b = mpz_sizeinbase(z, 2);
    if (b > gstat.max_bits) gstat.max_bits = b;
}

// 0 = auto (exact __int128 / stack 256-bit, GMP fallback), 1 = GMP only, 2 = i128 only.
static int g_arith_mode = 0;
static uint64_t g_fast_ok = 0;
static uint64_t g_fast_gmp = 0;
static uint64_t g_fast_reject = 0;

struct ParentProj;
enum PrepStatus : int { PREP_OK = 0, PREP_REJECT = 1, PREP_OVERFLOW = 2 };
static PrepStatus prepare_i128_impl(ParentProj& pp, const int64_t* M);
// 1 accept, 0 reject.
static int check_border_i128_impl(ParentProj& pp, const int64_t* c, int64_t delta);

// ---------------------------------------------------------------------------
// Exact symmetric fraction-free Bareiss over GMP (standalone, for controls/selftest).

// v5: pivot index sequence (in matrix order) of the last `GB->psd_rank` run
// that returned true, g_psd_pivots[0..rank-1]. Used by cd08_block_r4 to read
// the Bareiss leading principal minors D_1..D_r = GB->A[piv][piv] of the full
// block for the W15 corank-0 Hasse gate. Pure recording; no behavior change.
static int g_psd_pivots[110];

struct Bareiss {
    static constexpr int MAXN = 110;
    mpz_t A[MAXN][MAXN];
    mpz_t prev, num, tmp, quot, rem, pivot;
    uint64_t max_bits = 0;

    Bareiss() {
        for (int i = 0; i < MAXN; ++i)
            for (int j = 0; j < MAXN; ++j) mpz_init2(A[i][j], 256);
        mpz_init2(prev, 256);
        mpz_init2(num, 512);
        mpz_init2(tmp, 512);
        mpz_init2(quot, 512);
        mpz_init2(rem, 256);
        mpz_init2(pivot, 256);
    }
    ~Bareiss() {
        for (int i = 0; i < MAXN; ++i)
            for (int j = 0; j < MAXN; ++j) mpz_clear(A[i][j]);
        mpz_clear(prev);
        mpz_clear(num);
        mpz_clear(tmp);
        mpz_clear(quot);
        mpz_clear(rem);
        mpz_clear(pivot);
    }

    void note(const mpz_t z) {
        if (mpz_sgn(z) == 0) return;
        size_t b = mpz_sizeinbase(z, 2);
        if (b > max_bits) max_bits = b;
        if (b > gstat.max_bits) gstat.max_bits = b;
    }

    // PSD and rank <= rmax. Exact divisibility is mandatory.
    bool psd_rank(const int64_t* M, int n, int rmax, int* rank_out) {
        ++gstat.bareiss_calls;
        if (n < 0 || n > MAXN) {
            std::fprintf(stderr, "bareiss n=%d\n", n);
            std::abort();
        }
        if (n == 0) {
            if (rank_out) *rank_out = 0;
            return true;
        }
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) mpz_set_si(A[i][j], (long)M[i * n + j]);
        mpz_set_si(prev, 1);
        int rank = 0;
        for (int k = 0; k < n; ++k) {
            if (mpz_sgn(A[k][k]) < 0) {
                if (rank_out) *rank_out = rank;
                return false;
            }
            if (mpz_sgn(A[k][k]) == 0) {
                for (int j = k + 1; j < n; ++j) {
                    if (mpz_sgn(A[k][j]) != 0) {
                        if (rank_out) *rank_out = rank;
                        return false;
                    }
                }
                continue;
            }
            ++rank;
            g_psd_pivots[rank - 1] = k;
            if (rank > rmax) {
                if (rank_out) *rank_out = rank;
                return false;
            }
            note(A[k][k]);
            if (k + 1 == n) break;
            mpz_set(pivot, A[k][k]);
            for (int i = k + 1; i < n; ++i) {
                for (int j = i; j < n; ++j) {
                    mpz_mul(num, pivot, A[i][j]);
                    mpz_mul(tmp, A[i][k], A[k][j]);
                    mpz_sub(num, num, tmp);
                    mpz_fdiv_qr(quot, rem, num, prev);
                    if (mpz_sgn(rem) != 0) {
                        std::fprintf(stderr, "bareiss exact division failed at k=%d i=%d j=%d\n", k, i, j);
                        std::abort();
                    }
                    mpz_set(A[i][j], quot);
                    if (i != j) mpz_set(A[j][i], quot);
                    note(quot);
                }
            }
            mpz_set(prev, pivot);
        }
        if (rank_out) *rank_out = rank;
        return true;
    }
};

static Bareiss* GB = nullptr;

// ---------------------------------------------------------------------------
// Exact GMP Parent Adjugate + Kernel Bordering (O(r_P^2) per child, ZERO floats).

struct ParentProj {
    static constexpr int MAXN = 44;
    static constexpr int MAXR = 22;

    bool parent_ok = false;
    bool use_i128 = false;
    int child_bits = 0;
    int n = 0;
    int rP = 0;
    int nF = 0;
    int rmax = 0;
    int P[MAXR]{};
    int F[MAXN]{};

    // Stored parent data (pre-allocated once at startup).
    mpz_t D;                  // det(M_{PP}) > 0 (1 if rP == 0)
    mpz_t adj[MAXR][MAXR];    // adj(M_{PP}) = D * M_{PP}^{-1}
    mpz_t ker_f[MAXN];        // k_f[f] > 0 (gcd-reduced)
    mpz_t ker_P[MAXN][MAXR];  // k_f[P[a]] (gcd-reduced)

    // Scratch buffers for prepare() and check_child() (zero per-child allocations).
    mpz_t work[MAXN][MAXN];
    mpz_t aug[MAXR][2 * MAXR];
    mpz_t prev, pivot, num, tmp, quot, rem, gval, acc, row_acc, quad, delta_x;

    __int128 D128 = 1;
    __int128 adj128[MAXR][MAXR]{};
    __int128 ker_f128[MAXN]{};
    __int128 ker_P128[MAXN][MAXR]{};

    // v5 W15 Hasse: Bareiss leading principal minors along the pivot order.
    // minors128[i] = D_{i+1} for i = 0..rP-1 (valid when use_i128); minors[i]
    // (mpz) is the same value in the GMP fallback path. minors[rP-1] == D ==
    // det(M_PP). All minors of a PSD parent are strictly positive.
    __int128 minors128[MAXR]{};
    mpz_t minors[MAXR];

    ParentProj() {
        mpz_init2(D, 256);
        for (int i = 0; i < MAXR; ++i)
            for (int j = 0; j < MAXR; ++j) mpz_init2(adj[i][j], 256);
        for (int i = 0; i < MAXN; ++i) {
            mpz_init2(ker_f[i], 256);
            for (int j = 0; j < MAXR; ++j) mpz_init2(ker_P[i][j], 256);
        }
        for (int i = 0; i < MAXR; ++i) mpz_init2(minors[i], 512);
        for (int i = 0; i < MAXN; ++i)
            for (int j = 0; j < MAXN; ++j) mpz_init2(work[i][j], 256);
        for (int i = 0; i < MAXR; ++i)
            for (int j = 0; j < 2 * MAXR; ++j) mpz_init2(aug[i][j], 256);
        mpz_init2(prev, 256);
        mpz_init2(pivot, 256);
        mpz_init2(num, 512);
        mpz_init2(tmp, 512);
        mpz_init2(quot, 512);
        mpz_init2(rem, 256);
        mpz_init2(gval, 256);
        mpz_init2(acc, 512);
        mpz_init2(row_acc, 512);
        mpz_init2(quad, 512);
        mpz_init2(delta_x, 512);
    }

    ~ParentProj() {
        mpz_clear(D);
        for (int i = 0; i < MAXR; ++i)
            for (int j = 0; j < MAXR; ++j) mpz_clear(adj[i][j]);
        for (int i = 0; i < MAXN; ++i) {
            mpz_clear(ker_f[i]);
            for (int j = 0; j < MAXR; ++j) mpz_clear(ker_P[i][j]);
        }
        for (int i = 0; i < MAXR; ++i) mpz_clear(minors[i]);
        for (int i = 0; i < MAXN; ++i)
            for (int j = 0; j < MAXN; ++j) mpz_clear(work[i][j]);
        for (int i = 0; i < MAXR; ++i)
            for (int j = 0; j < 2 * MAXR; ++j) mpz_clear(aug[i][j]);
        mpz_clear(prev);
        mpz_clear(pivot);
        mpz_clear(num);
        mpz_clear(tmp);
        mpz_clear(quot);
        mpz_clear(rem);
        mpz_clear(gval);
        mpz_clear(acc);
        mpz_clear(row_acc);
        mpz_clear(quad);
        mpz_clear(delta_x);
    }

    // Prepare from an explicit n x n symmetric integer matrix M with rank cap rmax_in.
    void prepare_matrix(const int64_t* M, int n_in, int rmax_in) {
        ++gstat.bareiss_parents;
        if (n_in < 0 || n_in > MAXN || rmax_in > MAXR) {
            std::fprintf(stderr, "ParentProj bounds n=%d rmax=%d\n", n_in, rmax_in);
            std::abort();
        }
        parent_ok = false;
        use_i128 = false;
        child_bits = 0;
        n = n_in;
        rmax = rmax_in;
        rP = 0;
        nF = 0;

        if (n == 0) {
            mpz_set_si(D, 1);
            D128 = 1;
            use_i128 = true;
            parent_ok = true;
            ++g_fast_ok;
            return;
        }
        if (g_arith_mode != 1) {
            PrepStatus st = prepare_i128_impl(*this, M);
            if (st == PREP_OK) {
                ++g_fast_ok;
                return;
            }
            if (st == PREP_REJECT) {
                ++g_fast_reject;
                return;
            }
            ++g_fast_gmp;
            use_i128 = false;
            parent_ok = false;
            rP = 0;
            nF = 0;
            if (g_arith_mode == 2) return;
        }

        // Step 1: Exact GMP symmetric fraction-free Bareiss on M -> P, F, rP, D.
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) mpz_set_si(work[i][j], (long)M[i * n + j]);
        mpz_set_si(prev, 1);
        for (int k = 0; k < n; ++k) {
            int sgn = mpz_sgn(work[k][k]);
            if (sgn < 0) return;
            if (sgn == 0) {
                for (int j = k + 1; j < n; ++j) {
                    if (mpz_sgn(work[k][j]) != 0) return;
                }
                F[nF++] = k;
                continue;
            }
            if (rP + 1 > rmax) return;
            mpz_set(minors[rP], work[k][k]);
            P[rP++] = k;
            note_bits(work[k][k]);
            mpz_set(pivot, work[k][k]);
            if (k + 1 < n) {
                for (int i = k + 1; i < n; ++i) {
                    for (int j = i; j < n; ++j) {
                        mpz_mul(num, pivot, work[i][j]);
                        mpz_mul(tmp, work[i][k], work[k][j]);
                        mpz_sub(num, num, tmp);
                        mpz_fdiv_qr(quot, rem, num, prev);
                        if (mpz_sgn(rem) != 0) {
                            std::fprintf(stderr, "parent bareiss exact div failed k=%d i=%d j=%d\n", k, i, j);
                            std::abort();
                        }
                        mpz_set(work[i][j], quot);
                        if (i != j) mpz_set(work[j][i], quot);
                        note_bits(quot);
                    }
                }
            }
            mpz_set(prev, pivot);
        }
        mpz_set(D, prev);
        note_bits(D);

        if (rP == 0) {
            // M == 0: kernel is I_n.
            parent_ok = true;
            return;
        }

        // Step 2: Exact GMP fraction-free Gauss-Jordan on [M_{PP} | I_{rP}] -> adj(M_{PP}).
        // Because M_{PP} is SPD, all leading principal minors are strictly positive (no pivoting).
        int r = rP;
        for (int i = 0; i < r; ++i) {
            for (int j = 0; j < r; ++j) {
                mpz_set_si(aug[i][j], (long)M[P[i] * n + P[j]]);
                mpz_set_si(aug[i][r + j], (i == j) ? 1L : 0L);
            }
        }
        mpz_set_si(prev, 1);
        for (int k = 0; k < r; ++k) {
            if (mpz_sgn(aug[k][k]) <= 0) {
                std::fprintf(stderr, "adjugate non-positive pivot at k=%d\n", k);
                std::abort();
            }
            mpz_set(pivot, aug[k][k]);
            note_bits(pivot);
            for (int i = 0; i < r; ++i) {
                if (i == k) continue;
                // Left half columns k+1..r-1
                for (int j = k + 1; j < r; ++j) {
                    mpz_mul(num, pivot, aug[i][j]);
                    mpz_mul(tmp, aug[i][k], aug[k][j]);
                    mpz_sub(num, num, tmp);
                    mpz_fdiv_qr(quot, rem, num, prev);
                    if (mpz_sgn(rem) != 0) {
                        std::fprintf(stderr, "adjugate left exact div failed k=%d i=%d j=%d\n", k, i, j);
                        std::abort();
                    }
                    mpz_set(aug[i][j], quot);
                    note_bits(quot);
                }
                // Right half columns r..r+k (columns > r+k in row k are 0; for i > k, aug[i][r+i] becomes pivot)
                for (int j = r; j <= r + k; ++j) {
                    mpz_mul(num, pivot, aug[i][j]);
                    mpz_mul(tmp, aug[i][k], aug[k][j]);
                    mpz_sub(num, num, tmp);
                    mpz_fdiv_qr(quot, rem, num, prev);
                    if (mpz_sgn(rem) != 0) {
                        std::fprintf(stderr, "adjugate right exact div failed k=%d i=%d j=%d\n", k, i, j);
                        std::abort();
                    }
                    mpz_set(aug[i][j], quot);
                    note_bits(quot);
                }
                if (i > k) {
                    mpz_set(aug[i][r + i], pivot);
                }
            }
            mpz_set(prev, pivot);
        }
        if (mpz_cmp(prev, D) != 0) {
            std::fprintf(stderr, "adjugate det mismatch with Bareiss D\n");
            std::abort();
        }
        for (int i = 0; i < r; ++i)
            for (int j = 0; j < r; ++j) mpz_set(adj[i][j], aug[i][r + j]);

        // Step 3: Exact GMP kernel columns k_f for each f in F, gcd-reduced.
        // k_f[f] = D, k_f[P[a]] = -sum_b adj[a][b] * M[P[b], f], k_f[F \ {f}] = 0.
        for (int fi = 0; fi < nF; ++fi) {
            int f = F[fi];
            mpz_set(ker_f[fi], D);
            mpz_set(gval, D);
            for (int a = 0; a < r; ++a) {
                mpz_set_si(acc, 0);
                for (int b = 0; b < r; ++b) {
                    int64_t mbf = M[P[b] * n + f];
                    if (mbf == 0) continue;
                    mpz_mul_si(tmp, adj[a][b], (long)mbf);
                    mpz_add(acc, acc, tmp);
                }
                mpz_neg(ker_P[fi][a], acc);
                if (mpz_sgn(ker_P[fi][a]) != 0) {
                    mpz_gcd(gval, gval, ker_P[fi][a]);
                }
            }
            if (mpz_cmp_ui(gval, 1) > 0) {
                mpz_fdiv_qr(quot, rem, ker_f[fi], gval);
                if (mpz_sgn(rem) != 0) {
                    std::fprintf(stderr, "kernel gcd div failed on f\n");
                    std::abort();
                }
                mpz_set(ker_f[fi], quot);
                for (int a = 0; a < r; ++a) {
                    mpz_fdiv_qr(quot, rem, ker_P[fi][a], gval);
                    if (mpz_sgn(rem) != 0) {
                        std::fprintf(stderr, "kernel gcd div failed on P\n");
                        std::abort();
                    }
                    mpz_set(ker_P[fi][a], quot);
                }
            }
            note_bits(ker_f[fi]);
        }
        parent_ok = true;
    }

    // Exact bordered PSD + rank <= rmax check for border column c[0..n-1] and diagonal delta.
    bool check_border(const int64_t* c, int64_t delta) {
        ++gstat.adjugate_checks;
        if (!parent_ok) return false;
        if (use_i128) return check_border_i128_impl(*this, c, delta) != 0;
        if (rP == 0) {
            for (int i = 0; i < n; ++i) {
                if (c[i] != 0) {
                    ++gstat.killed_ker;
                    return false;
                }
            }
            if (delta < 0) return false;
            if (delta == 0) return true;
            return 1 <= rmax;
        }

        // 1. Exact kernel orthogonality checks: k_f^T c == 0 for all f in F.
        int64_t cP[MAXR];
        for (int a = 0; a < rP; ++a) cP[a] = c[P[a]];

        for (int fi = 0; fi < nF; ++fi) {
            mpz_mul_si(acc, ker_f[fi], (long)c[F[fi]]);
            for (int a = 0; a < rP; ++a) {
                if (cP[a] == 0) continue;
                mpz_mul_si(tmp, ker_P[fi][a], (long)cP[a]);
                mpz_add(acc, acc, tmp);
            }
            if (mpz_sgn(acc) != 0) {
                ++gstat.killed_ker;
                return false;
            }
        }

        // 2. Exact bordered determinant Delta_x = D * delta - c_P^T adj c_P.
        // Exploit symmetry: sum_i adj[i][i]*c_i^2 + 2 * sum_i c_i * sum_{j>i} adj[i][j]*c_j.
        mpz_set_si(quad, 0);
        for (int i = 0; i < rP; ++i) {
            int64_t ci = cP[i];
            if (ci == 0) continue;
            mpz_mul_si(tmp, adj[i][i], (long)(ci * ci));
            mpz_add(quad, quad, tmp);
            mpz_set_si(row_acc, 0);
            for (int j = i + 1; j < rP; ++j) {
                int64_t cj = cP[j];
                if (cj == 0) continue;
                mpz_mul_si(tmp, adj[i][j], (long)cj);
                mpz_add(row_acc, row_acc, tmp);
            }
            if (mpz_sgn(row_acc) != 0) {
                mpz_mul_si(tmp, row_acc, (long)(2 * ci));
                mpz_add(quad, quad, tmp);
            }
        }
        mpz_mul_si(delta_x, D, (long)delta);
        mpz_sub(delta_x, delta_x, quad);
        note_bits(delta_x);
        int sgn = mpz_sgn(delta_x);
        if (sgn < 0) return false;
        if (sgn == 0) return true;
        return (rP + 1) <= rmax;
    }
};

static ParentProj* GPROJ[4] = {nullptr, nullptr, nullptr, nullptr};

// ---------------------------------------------------------------------------
// Exact F_7 Gauss-Jordan + Mod-49 (Leg49 + Rank2_49) + Mod-343 (Val7_Odd).

static constexpr int kR13 = 13;
static constexpr int kGE = 80;

struct GE {
    int rank = 0;
    int det = 1;
    int piv[kGE];
    int R[kGE][kGE];
};

static GE ge_mod7(const int Ain[][kGE], int n) {
    GE ge;
    ge.rank = 0;
    ge.det = 1;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) ge.R[i][j] = mod7(Ain[i][j]);
    int det = 1;
    int swaps = 0;
    int rank = 0;
    for (int c = 0; c < n && rank < n; ++c) {
        int piv = -1;
        for (int i = rank; i < n; ++i) {
            if (ge.R[i][c] != 0) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int j = c; j < n; ++j) std::swap(ge.R[rank][j], ge.R[piv][j]);
            ++swaps;
        }
        int pv = ge.R[rank][c];
        det = (int)((unsigned)(det * pv) % 7u);
        int inv = kInv7[pv];
        for (int j = c; j < n; ++j) ge.R[rank][j] = (int)((unsigned)(ge.R[rank][j] * inv) % 7u);
        for (int i = 0; i < n; ++i) {
            if (i == rank || ge.R[i][c] == 0) continue;
            int f = ge.R[i][c];
            for (int j = c; j < n; ++j)
                ge.R[i][j] = (int)((unsigned)(ge.R[i][j] + 42 - f * ge.R[rank][j]) % 7u);
        }
        ge.piv[rank++] = c;
    }
    ge.rank = rank;
    if (rank == 0) {
        ge.det = 1;
        return ge;
    }
    ge.det = (swaps & 1) ? ((7 - det) % 7) : det;
    return ge;
}

static int principal_det(const int A[][kGE], const int* piv, int r) {
    if (r <= 0) return 1;
    int sub[kGE][kGE];
    for (int i = 0; i < r; ++i)
        for (int j = 0; j < r; ++j) sub[i][j] = A[piv[i]][piv[j]];
    GE g = ge_mod7(sub, r);
    if (g.rank != r) return 0;
    return g.det;
}

static int det_mod7_pp(const int A[][kGE], const int* piv, int r) {
    if (r <= 0) return 1;
    if (r > 16) return principal_det(A, piv, r);
    int M[16][16];
    for (int i = 0; i < r; ++i)
        for (int j = 0; j < r; ++j) M[i][j] = mod7(A[piv[i]][piv[j]]);
    int det = 1;
    int swaps = 0;
    for (int c = 0; c < r; ++c) {
        int pivr = -1;
        for (int i = c; i < r; ++i) {
            if (M[i][c] != 0) {
                pivr = i;
                break;
            }
        }
        if (pivr < 0) return 0;
        if (pivr != c) {
            for (int j = c; j < r; ++j) std::swap(M[c][j], M[pivr][j]);
            ++swaps;
        }
        int pv = M[c][c];
        det = (int)((unsigned)(det * pv) % 7u);
        int invp = kInv7[pv];
        for (int i = c + 1; i < r; ++i) {
            if (M[i][c] == 0) continue;
            int f = (int)((unsigned)(M[i][c] * invp) % 7u);
            for (int j = c + 1; j < r; ++j)
                M[i][j] = (int)((unsigned)(M[i][j] + 42 - f * M[c][j]) % 7u);
        }
    }
    return (swaps & 1) ? ((7 - det) % 7) : det;
}

static bool r13_accept(const int A[][kGE], int n) {
    GE g = ge_mod7(A, n);
    if (g.rank > kR13) return false;
    if (g.rank < kR13) return true;
    int det = principal_det(A, g.piv, g.rank);
    return qr7(det);
}

static bool invert_pp_det(const int A[][kGE], const int* piv, int r, int inv[16][16], int* det_out) {
    if (r <= 0 || r > 16) return false;
    int M[16][32];
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j < r; ++j) M[i][j] = mod7(A[piv[i]][piv[j]]);
        for (int j = 0; j < r; ++j) M[i][r + j] = (i == j);
    }
    int det = 1;
    int swaps = 0;
    for (int c = 0; c < r; ++c) {
        int pivr = -1;
        for (int i = c; i < r; ++i)
            if (M[i][c] != 0) {
                pivr = i;
                break;
            }
        if (pivr < 0) {
            if (det_out) *det_out = 0;
            return false;
        }
        if (pivr != c) {
            for (int j = c; j < 2 * r; ++j) std::swap(M[c][j], M[pivr][j]);
            ++swaps;
        }
        int pv = M[c][c];
        det = (int)((unsigned)(det * pv) % 7u);
        int invp = kInv7[pv];
        for (int j = c; j < 2 * r; ++j) M[c][j] = (int)((unsigned)(M[c][j] * invp) % 7u);
        for (int i = 0; i < r; ++i) {
            if (i == c || M[i][c] == 0) continue;
            int f = M[i][c];
            for (int j = c; j < 2 * r; ++j)
                M[i][j] = (int)((unsigned)(M[i][j] + 42 - f * M[c][j]) % 7u);
        }
    }
    if (det_out) *det_out = (swaps & 1) ? ((7 - det) % 7) : det;
    for (int i = 0; i < r; ++i)
        for (int j = 0; j < r; ++j) inv[i][j] = M[i][r + j];
    return true;
}

static bool invert_pp(const int A[][kGE], const int* piv, int r, int inv[16][16]) {
    return invert_pp_det(A, piv, r, inv, nullptr);
}

// Compute Hensel inverse X1 = B_{PP}^{-1} mod 49 and optionally X2 = B_{PP}^{-1} mod 343.
static void hensel_lift_inv(const int Bpp[16][16], const int X0[16][16], int r,
                            int X1[16][16], bool need343, int X2[16][16]) {
    int BX[16][16];
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j < r; ++j) {
            int64_t s = 0;
            for (int t = 0; t < r; ++t) s += (int64_t)Bpp[i][t] * X0[t][j];
            BX[i][j] = mod49((i == j ? 2 : 0) - s);
        }
    }
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j < r; ++j) {
            int64_t s = 0;
            for (int t = 0; t < r; ++t) s += (int64_t)X0[i][t] * BX[t][j];
            X1[i][j] = mod49(s);
        }
    }
    if (!need343) return;
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j < r; ++j) {
            int64_t s = 0;
            for (int t = 0; t < r; ++t) s += (int64_t)Bpp[i][t] * X1[t][j];
            BX[i][j] = mod343((i == j ? 2 : 0) - s);
        }
    }
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j < r; ++j) {
            int64_t s = 0;
            for (int t = 0; t < r; ++t) s += (int64_t)X1[i][t] * BX[t][j];
            X2[i][j] = mod343(s);
        }
    }
}

// Full matrix mod-49 / mod-343 evaluator (used by RAWMOD49, RAWMOD343, and root checks).
static bool raw_mod7adic_accept(const int64_t* Braw, int n, bool check_val7) {
    if (n <= 0 || n > kGE) return true;
    int A7[kGE][kGE];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) A7[i][j] = mod7((int)(Braw[i * n + j] % 7));
    GE ge = ge_mod7(A7, n);
    int r = ge.rank;
    if (r != 12 && r != 13) return true;
    int k = n - r;
    if (k <= 0) return true;

    bool is_piv[kGE] = {};
    for (int a = 0; a < r; ++a) is_piv[ge.piv[a]] = true;
    int F[kGE];
    int nf = 0;
    for (int i = 0; i < n; ++i)
        if (!is_piv[i]) F[nf++] = i;

    int X0[16][16];
    if (!invert_pp(A7, ge.piv, r, X0)) {
        std::fprintf(stderr, "raw_mod7adic invert_pp failed on symmetric matrix\n");
        std::abort();
    }
    int Bpp[16][16];
    for (int i = 0; i < r; ++i)
        for (int j = 0; j < r; ++j) Bpp[i][j] = mod343(Braw[ge.piv[i] * n + ge.piv[j]]);

    bool do343 = check_val7 && (r == 13);
    int X1[16][16], X2[16][16];
    hensel_lift_inv(Bpp, X0, r, X1, do343, X2);

    int Bfp[kGE][16];
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < r; ++j) Bfp[i][j] = mod343(Braw[F[i] * n + ge.piv[j]]);

    int SF[kGE][kGE];
    int S343[kGE][kGE];

    if (do343) {
        int W343[kGE][16];
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < r; ++j) {
                int64_t s = 0;
                for (int t = 0; t < r; ++t) s += (int64_t)Bfp[i][t] * X2[t][j];
                W343[i][j] = mod343(s);
            }
        }
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < k; ++j) {
                int64_t s = 0;
                for (int t = 0; t < r; ++t) s += (int64_t)W343[i][t] * Bfp[j][t];
                int v343 = mod343(Braw[F[i] * n + F[j]] - s);
                S343[i][j] = v343;
                int v49 = v343 % 49;
                if (v49 % 7 != 0) {
                    std::fprintf(stderr, "S343 not div by 7\n");
                    std::abort();
                }
                SF[i][j] = v49 / 7;
            }
        }
    } else {
        int W49[kGE][16];
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < r; ++j) {
                int64_t s = 0;
                for (int t = 0; t < r; ++t) s += (int64_t)(Bfp[i][t] % 49) * X1[t][j];
                W49[i][j] = mod49(s);
            }
        }
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < k; ++j) {
                int64_t s = 0;
                for (int t = 0; t < r; ++t) s += (int64_t)W49[i][t] * (Bfp[j][t] % 49);
                int v49 = mod49(Braw[F[i] * n + F[j]] - s);
                if (v49 % 7 != 0) {
                    std::fprintf(stderr, "S49 not div by 7\n");
                    std::abort();
                }
                SF[i][j] = v49 / 7;
            }
        }
    }

    // Leg49 + Rank2_49 (when k >= 2).
    if (k >= 2) {
        for (int i = 0; i < k; ++i) {
            for (int j = i + 1; j < k; ++j) {
                int d2 = mod7(SF[i][i] * SF[j][j] - SF[i][j] * SF[i][j]);
                if (d2 == 3 || d2 == 5 || d2 == 6) return false;
            }
        }
        if (k >= 3) {
            GE gs = ge_mod7(SF, k);
            if (gs.rank > 2) return false;
        }
    }

    // Val7_Odd (STRICTLY when r == 13!).
    if (do343) {
        for (int i = 0; i < k; ++i) {
            if ((S343[i][i] % 49 == 0) && (S343[i][i] != 0)) return false;
        }
        for (int i = 0; i < k; ++i) {
            for (int j = i + 1; j < k; ++j) {
                int d2 = mod7(SF[i][i] * SF[j][j] - SF[i][j] * SF[i][j]);
                if (d2 != 0) continue;
                if (SF[i][i] == 0 && SF[i][j] == 0 && SF[j][j] == 0) continue;
                int a, b;
                if (SF[i][i] != 0) {
                    a = mod7(-SF[i][j]);
                    b = SF[i][i];
                } else {
                    a = SF[j][j];
                    b = mod7(-SF[i][j]);
                }
                int q343 = mod343((int64_t)a * a * S343[i][i] +
                                  2LL * a * b * S343[i][j] +
                                  (int64_t)b * b * S343[j][j]);
                if ((q343 % 49 == 0) && (q343 != 0)) return false;
            }
        }
    }
    return true;
}

// ---------------------------------------------------------------------------
// Geometry, built from unordered pairs. Independent of any other engine.

static constexpr int kProjSQ = 0;
static constexpr int kProjSS = 1;
static constexpr int kProjRS = 2;
static constexpr int kProjRQ = 3;

template <int M>
struct Geom {
    static constexpr int NB = M * (M - 1) / 2;
    static constexpr int ORB = 2 * NB;
    static constexpr int DEG = 2 * (M - 1);
    static constexpr int PER = DEG;
    static constexpr int ROWTOT = DEG;

    int bi[NB], bj[NB];
    int cidx[M][M];
    int E[M][ORB];
    int gv[M][ORB];
    int Mq[ORB][ORB];
    int G[ORB][ORB];
    int lines[ORB][2];
    int on[M][PER];
    int non[M];

    struct Proj {
        int kind;  // 0 = S, 1 = Q
        int coeff, lam, rmax;
        int alpha, beta, gamma;
    };
    // Exact kill-rate short-circuit order: sQ (0), sS (1), rS (2), rQ (3).
    Proj P[4];

    int C(const Proj& p, int i, int j) const {
        if (p.kind == 0) return (i == j ? DEG : 0) - G[i][j];
        return p.alpha * (i == j) + p.beta + p.gamma * Mq[i][j];
    }

    static Geom build() {
        Geom g{};
        for (int i = 0; i < M; ++i)
            for (int j = 0; j < M; ++j) g.cidx[i][j] = -1;
        int c = 0;
        for (int i = 0; i < M; ++i) {
            for (int j = i + 1; j < M; ++j) {
                g.bi[c] = i;
                g.bj[c] = j;
                g.cidx[i][j] = g.cidx[j][i] = c;
                int op = 2 * c, om = 2 * c + 1;
                g.E[i][op] = g.E[j][op] = 1;
                g.E[i][om] = g.E[j][om] = 1;
                g.gv[i][op] = 1;
                g.gv[j][op] = 1;
                g.gv[i][om] = 1;
                g.gv[j][om] = -1;
                g.lines[op][0] = i;
                g.lines[op][1] = j;
                g.lines[om][0] = i;
                g.lines[om][1] = j;
                ++c;
            }
        }
        if (c != NB) {
            std::fprintf(stderr, "base count %d\n", c);
            std::abort();
        }
        for (int o = 0; o < ORB; ++o) {
            for (int w = 0; w < ORB; ++w) {
                int mq = 0, gg = 0;
                for (int v = 0; v < M; ++v) {
                    mq += g.E[v][o] * g.E[v][w];
                    gg += g.gv[v][o] * g.gv[v][w];
                }
                g.Mq[o][w] = mq;
                g.G[o][w] = gg;
            }
        }
        for (int v = 0; v < M; ++v) {
            int k = 0;
            for (int o = 0; o < ORB; ++o)
                if (g.E[v][o]) g.on[v][k++] = o;
            g.non[v] = k;
            if (k != PER) {
                std::fprintf(stderr, "line size %d\n", k);
                std::abort();
            }
        }
        for (int v = 0; v < M; ++v) {
            for (int u = 0; u < M; ++u) {
                int s = 0;
                for (int o = 0; o < ORB; ++o) s += g.gv[v][o] * g.gv[u][o];
                if (s != (v == u ? DEG : 0)) {
                    std::fprintf(stderr, "g g^T mismatch\n");
                    std::abort();
                }
            }
        }
        auto setp = [&](int i, int kind, int coeff, int lam, int rmax, int a, int b, int gam) {
            g.P[i] = Proj{kind, coeff, lam, rmax, a, b, gam};
        };
        if (M == 2) {
            setp(kProjSQ, 1, 0, 1, 0, 0, 0, 0);
            setp(kProjSS, 0, -2, 6, 0, 0, 0, 0);
            setp(kProjRS, 0, 1, 3, 0, 0, 0, 0);
            setp(kProjRQ, 1, 0, 1, 0, 0, 0, 0);
        } else if (M == 7) {
            setp(kProjSQ, 1, -2, 14, 15, 6, 1, -1);
            setp(kProjSS, 0, -4, 28, 15, 0, 0, 0);
            setp(kProjRS, 0, 3, 21, 20, 0, 0, 0);
            setp(kProjRQ, 1, 15, 105, 20, 60, -4, -3);
        } else if (M == 11) {
            setp(kProjSQ, 1, -15, 135, 44, 60, 4, -5);
            setp(kProjSS, 0, -5, 45, 44, 0, 0, 0);
            setp(kProjRS, 0, 4, 36, 55, 0, 0, 0);
            setp(kProjRQ, 1, 6, 54, 55, 30, -1, -1);
        } else {
            std::fprintf(stderr, "m not supported\n");
            std::abort();
        }
        for (int t = 0; t < 4; ++t) {
            long long tr = 0;
            for (int i = 0; i < ORB; ++i) tr += g.C(g.P[t], i, i);
            long long expect_r = (g.P[t].lam == 0) ? -1 : tr / g.P[t].lam;
            if (tr % g.P[t].lam != 0 || expect_r != g.P[t].rmax) {
                std::fprintf(stderr, "trace/rmax m=%d proj %d tr=%lld rmax %d\n", M, t, tr,
                             g.P[t].rmax);
                std::abort();
            }
        }
        return g;
    }
};

template <int M>
const Geom<M>& geom() {
    static Geom<M> g = Geom<M>::build();
    return g;
}

template <int ORB>
struct Child {
    int8_t q[ORB]{};
    int8_t s[ORB]{};
};

struct HierInfo {
    bool active = false;
    int tier = 0;     // 0 = star, 1 = single_arc, 2 = kneser0
    bool no_c4 = false;
};

// ---------------------------------------------------------------------------
// Track I predicates & single-rule predicates for controls.

template <int M>
static bool track_I_ids(const Geom<M>& g, const int* idxs, int n, const int8_t* Q, const int8_t* S,
                        bool allow_mate2) {
    constexpr int ORB = Geom<M>::ORB;
    auto at = [&](const int8_t* A, int i, int j) -> int { return A[i * ORB + j]; };
    bool inI[ORB] = {};
    for (int i = 0; i < n; ++i) inI[idxs[i]] = true;
    for (int i = 0; i < n; ++i) {
        int o = idxs[i];
        if (at(Q, o, o) != 0 || at(S, o, o) != 0) return false;
        int n2 = 0, rsum = 0;
        for (int j = 0; j < n; ++j) {
            int w = idxs[j];
            int q = at(Q, o, w);
            int s = at(S, o, w);
            if (q != at(Q, w, o) || s != at(S, w, o)) return false;
            if (q < 0 || q > 2 || s < -1 || s > 1) return false;
            if ((q == 1) != (s != 0)) return false;
            if (q == 2) ++n2;
            rsum += q;
        }
        if (n2 > 1 || rsum > g.ROWTOT) return false;
        int mo = o ^ 1;
        if (inI[mo]) {
            int qm = at(Q, o, mo);
            if (allow_mate2) {
                if (qm == 2 && n2 != 1) return false;
            } else if (qm > 1) {
                return false;
            }
        }
    }
    for (int v = 0; v < M; ++v) {
        int non = 0;
        for (int t = 0; t < g.non[v]; ++t)
            if (inI[g.on[v][t]]) ++non;
        if (!non) continue;
        bool full = non == g.non[v];
        for (int i = 0; i < n; ++i) {
            int o = idxs[i];
            int cap = 4 - 2 * g.E[v][o];
            int es = 0, ss = 0, ones = 0;
            for (int t = 0; t < g.non[v]; ++t) {
                int w = g.on[v][t];
                if (!inI[w]) continue;
                int q = at(Q, o, w);
                es += q;
                ss += g.gv[v][w] * at(S, o, w);
                if (q == 1) ++ones;
            }
            if (es > cap) return false;
            if (full && (es != cap || ss != 0)) return false;
            if (full && (ones & 1)) return false;
        }
    }
    for (int a = 0; a < n; ++a) {
        for (int b = a + 1; b < n; ++b) {
            int oa = idxs[a], ob = idxs[b];
            int dq = 4 - g.Mq[oa][ob] - at(Q, oa, ob);
            int rs = -(g.G[oa][ob] + at(S, oa, ob));
            for (int c = 0; c < n; ++c) {
                int oc = idxs[c];
                dq -= at(Q, oa, oc) * at(Q, ob, oc);
                rs -= at(S, oa, oc) * at(S, ob, oc);
            }
            int ar = iabs(rs);
            if (dq < ar || ((dq - ar) & 1)) return false;
        }
    }
    int partner[ORB];
    for (int i = 0; i < ORB; ++i) partner[i] = -1;
    for (int i = 0; i < n; ++i) {
        int o = idxs[i];
        int p = -1;
        for (int j = 0; j < n; ++j) {
            int w = idxs[j];
            if (at(Q, o, w) == 2) p = w;
        }
        partner[o] = p;
    }
    for (int i = 0; i < n; ++i) {
        int o = idxs[i];
        int p = partner[o];
        if (p < 0) continue;
        for (int j = 0; j < n; ++j) {
            int w = idxs[j];
            if (at(Q, w, o) == 1 && at(Q, w, p) == 1) {
                int wp = partner[w];
                if (wp < 0) continue;
                if (at(Q, wp, o) != 0 || at(Q, wp, p) != 0) return false;
            }
        }
    }
    for (int i = 0; i < n; ++i) {
        int o = idxs[i];
        int mo = o ^ 1;
        if (!inI[mo] || at(Q, o, mo) != 1) continue;
        for (int j = 0; j < n; ++j) {
            int w = idxs[j];
            if (g.Mq[o][w] == 1 && at(Q, o, w) * at(Q, mo, w) != 0) return false;
        }
    }
    for (int v = 0; v < M; ++v) {
        bool full = true;
        for (int t = 0; t < g.non[v]; ++t)
            if (!inI[g.on[v][t]]) full = false;
        if (!full) continue;
        int off = 0;
        for (int t = 0; t < g.non[v]; ++t) {
            int o = g.on[v][t];
            int p = partner[o];
            bool on = false;
            if (p >= 0) {
                for (int u = 0; u < g.non[v]; ++u)
                    if (g.on[v][u] == p) on = true;
            }
            if (p < 0 || !on) ++off;
        }
        if (off == 2) return false;
        int nc[ORB] = {};
        int nb0[ORB], nb1[ORB];
        for (int t = 0; t < g.non[v]; ++t) {
            int o = g.on[v][t];
            for (int u = 0; u < g.non[v]; ++u) {
                int w = g.on[v][u];
                if (w != o && at(Q, o, w) == 1) {
                    if (nc[o] == 0) nb0[o] = w;
                    else if (nc[o] == 1) nb1[o] = w;
                    ++nc[o];
                }
            }
        }
        bool seen[ORB] = {};
        for (int t = 0; t < g.non[v]; ++t) {
            int o = g.on[v][t];
            if (seen[o] || nc[o] != 2) continue;
            int clen = 1;
            seen[o] = true;
            int prev = o, cur = nb0[o];
            bool good = true;
            int guard = 0;
            while (cur != o) {
                if (seen[cur] || nc[cur] != 2) {
                    good = false;
                    break;
                }
                seen[cur] = true;
                ++clen;
                int a = nb0[cur], b = nb1[cur];
                int nxt = (a != prev) ? a : b;
                prev = cur;
                cur = nxt;
                if (++guard > g.PER) {
                    good = false;
                    break;
                }
            }
            if (good && (clen & 1)) return false;
        }
    }
    if (M == 7) {
        for (int v = 0; v < 7; ++v) {
            int bases[6];
            int nb = 0;
            for (int j = 0; j < 7; ++j) {
                if (j == v) continue;
                int a = v < j ? v : j;
                int b = v < j ? j : v;
                bases[nb++] = g.cidx[a][b];
            }
            for (int i0 = 0; i0 < nb; ++i0)
                for (int i1 = i0 + 1; i1 < nb; ++i1)
                    for (int i2 = i1 + 1; i2 < nb; ++i2) {
                        int cs[3] = {bases[i0], bases[i1], bases[i2]};
                        int orbs[6];
                        for (int t = 0; t < 3; ++t) {
                            orbs[2 * t] = 2 * cs[t];
                            orbs[2 * t + 1] = 2 * cs[t] + 1;
                        }
                        bool all = true;
                        for (int t = 0; t < 6; ++t)
                            if (!inI[orbs[t]]) all = false;
                        if (!all) continue;
                        bool inside[ORB] = {};
                        for (int t = 0; t < 6; ++t) inside[orbs[t]] = true;
                        bool closed = true;
                        for (int t = 0; t < 6 && closed; ++t) {
                            int o = orbs[t];
                            for (int j = 0; j < n; ++j) {
                                int w = idxs[j];
                                if (!inside[w] && at(Q, o, w) > 0) {
                                    closed = false;
                                    break;
                                }
                            }
                        }
                        if (closed) return false;
                    }
        }
    }
    return true;
}

template <int M>
static bool rule_allows(const Geom<M>& g, const string& rule, const int* idxs, int n, const int8_t* Q) {
    constexpr int ORB = Geom<M>::ORB;
    auto at = [&](int i, int j) -> int { return Q[i * ORB + j]; };
    bool inI[ORB] = {};
    for (int i = 0; i < n; ++i) inI[idxs[i]] = true;
    int partner[ORB];
    for (int i = 0; i < ORB; ++i) partner[i] = -1;
    for (int i = 0; i < n; ++i) {
        int o = idxs[i];
        int p = -1;
        for (int j = 0; j < n; ++j)
            if (at(o, idxs[j]) == 2) p = idxs[j];
        partner[o] = p;
    }
    auto line_full = [&](int v) {
        for (int t = 0; t < g.non[v]; ++t)
            if (!inI[g.on[v][t]]) return false;
        return true;
    };
    if (rule == "parity") {
        for (int v = 0; v < M; ++v) {
            if (!line_full(v)) continue;
            for (int i = 0; i < n; ++i) {
                int o = idxs[i];
                int ones = 0;
                for (int t = 0; t < g.non[v]; ++t)
                    if (at(o, g.on[v][t]) == 1) ++ones;
                if (ones & 1) return false;
            }
        }
        return true;
    }
    if (rule == "b1") {
        for (int v = 0; v < M; ++v) {
            if (!line_full(v)) continue;
            int off = 0;
            for (int t = 0; t < g.non[v]; ++t) {
                int o = g.on[v][t];
                int p = partner[o];
                bool on = false;
                if (p >= 0)
                    for (int u = 0; u < g.non[v]; ++u)
                        if (g.on[v][u] == p) on = true;
                if (p < 0 || !on) ++off;
            }
            if (off == 2) return false;
        }
        return true;
    }
    if (rule == "odd") {
        for (int v = 0; v < M; ++v) {
            if (!line_full(v)) continue;
            int nc[ORB] = {};
            int nb0[ORB], nb1[ORB];
            for (int t = 0; t < g.non[v]; ++t) {
                int o = g.on[v][t];
                for (int u = 0; u < g.non[v]; ++u) {
                    int w = g.on[v][u];
                    if (w != o && at(o, w) == 1) {
                        if (nc[o] == 0) nb0[o] = w;
                        else if (nc[o] == 1) nb1[o] = w;
                        ++nc[o];
                    }
                }
            }
            bool seen[ORB] = {};
            for (int t = 0; t < g.non[v]; ++t) {
                int o = g.on[v][t];
                if (seen[o] || nc[o] != 2) continue;
                int clen = 1;
                seen[o] = true;
                int prev = o, cur = nb0[o];
                bool good = true;
                int guard = 0;
                while (cur != o) {
                    if (seen[cur] || nc[cur] != 2) {
                        good = false;
                        break;
                    }
                    seen[cur] = true;
                    ++clen;
                    int a = nb0[cur], b = nb1[cur];
                    int nxt = (a != prev) ? a : b;
                    prev = cur;
                    cur = nxt;
                    if (++guard > g.PER) {
                        good = false;
                        break;
                    }
                }
                if (good && (clen & 1)) return false;
            }
        }
        return true;
    }
    if (rule == "bu3") {
        if (M != 7) return true;
        for (int v = 0; v < 7; ++v) {
            int bases[6], nb = 0;
            for (int j = 0; j < 7; ++j) {
                if (j == v) continue;
                int a = v < j ? v : j, b = v < j ? j : v;
                bases[nb++] = g.cidx[a][b];
            }
            for (int i0 = 0; i0 < nb; ++i0)
                for (int i1 = i0 + 1; i1 < nb; ++i1)
                    for (int i2 = i1 + 1; i2 < nb; ++i2) {
                        int cs[3] = {bases[i0], bases[i1], bases[i2]};
                        int orbs[6];
                        for (int t = 0; t < 3; ++t) {
                            orbs[2 * t] = 2 * cs[t];
                            orbs[2 * t + 1] = 2 * cs[t] + 1;
                        }
                        bool all = true;
                        for (int t = 0; t < 6; ++t)
                            if (!inI[orbs[t]]) all = false;
                        if (!all) continue;
                        bool inside[ORB] = {};
                        for (int t = 0; t < 6; ++t) inside[orbs[t]] = true;
                        bool closed = true;
                        for (int t = 0; t < 6 && closed; ++t)
                            for (int j = 0; j < n; ++j) {
                                int w = idxs[j];
                                if (!inside[w] && at(orbs[t], w) > 0) {
                                    closed = false;
                                    break;
                                }
                            }
                        if (closed) return false;
                    }
        }
        return true;
    }
    if (rule == "a3") {
        for (int i = 0; i < n; ++i) {
            int o = idxs[i];
            int p = partner[o];
            if (p < 0) continue;
            for (int j = 0; j < n; ++j) {
                int w = idxs[j];
                if (at(w, o) == 1 && at(w, p) == 1) {
                    int wp = partner[w];
                    if (wp < 0) continue;
                    if (at(wp, o) != 0 || at(wp, p) != 0) return false;
                }
            }
        }
        return true;
    }
    if (rule == "arc") {
        for (int i = 0; i < n; ++i) {
            int o = idxs[i];
            int mo = o ^ 1;
            if (!inI[mo] || at(o, mo) != 1) continue;
            for (int j = 0; j < n; ++j) {
                int w = idxs[j];
                if (g.Mq[o][w] == 1 && at(o, w) * at(mo, w) != 0) return false;
            }
        }
        return true;
    }
    if (rule == "arc_partner") {
        for (int i = 0; i < n; ++i) {
            int o = idxs[i];
            int mo = o ^ 1;
            if (!inI[mo] || at(o, mo) != 1) continue;
            int p = partner[o];
            if (p >= 0 && g.Mq[o][p] != 0) return false;
        }
        return true;
    }
    if (rule == "star_cross") {
        for (int i = 0; i < n; ++i) {
            int o = idxs[i];
            int p = partner[o];
            if (p < 0 || g.Mq[o][p] != 1) continue;
            int mo = o ^ 1;
            if (inI[mo] && at(p, mo) != 0) return false;
        }
        return true;
    }
    if (rule == "hier_noc4") {
        for (int v = 1; v < M; ++v) {
            int lv[32], nl = 0;
            for (int t = 0; t < g.non[v]; ++t) {
                int o = g.on[v][t];
                if (inI[o]) lv[nl++] = o;
            }
            for (int a = 0; a < nl; ++a) {
                for (int c = a + 1; c < nl; ++c) {
                    int common = 0;
                    for (int b = 0; b < nl; ++b) {
                        if (b == a || b == c) continue;
                        if (at(lv[a], lv[b]) == 1 && at(lv[c], lv[b]) == 1) {
                            if (++common >= 2) return false;
                        }
                    }
                }
            }
        }
        return true;
    }
    std::fprintf(stderr, "unknown rule %s\n", rule.c_str());
    std::abort();
}

// ---------------------------------------------------------------------------
// CD08 on an explicit integer matrix, and on a placed frame.

static bool psd_cap(const int64_t* M, int n, int rmax) {
    int rk = 0;
    return GB->psd_rank(M, n, rmax, &rk);
}

template <int M>
static bool cd08_block(const Geom<M>& g, const int* idxs, int n, const int8_t* Q, const int8_t* S,
                       bool upper) {
    constexpr int ORB = Geom<M>::ORB;
    if (n > Bareiss::MAXN) {
        std::fprintf(stderr, "cd08 n\n");
        std::abort();
    }
    vector<int64_t> mat((size_t)n * n), up;
    if (upper) up.assign((size_t)n * n, 0);
    for (int t = 0; t < 4; ++t) {
        const auto& p = g.P[t];
        for (int a = 0; a < n; ++a) {
            int oa = idxs[a];
            for (int b = 0; b < n; ++b) {
                int ob = idxs[b];
                int64_t X = (p.kind == 0) ? S[oa * ORB + ob] : Q[oa * ORB + ob];
                int64_t v = g.C(p, oa, ob) + (int64_t)p.coeff * X;
                mat[(size_t)a * n + b] = v;
                if (upper) up[(size_t)a * n + b] = (a == b ? p.lam : 0) - v;
            }
        }
        if (!psd_cap(mat.data(), n, p.rmax)) return false;
        if (upper && !psd_cap(up.data(), n, n)) return false;
    }
    return true;
}

template <int M>
static bool idempotent_full(const Geom<M>& g, const int8_t* Q, const int8_t* S) {
    constexpr int ORB = Geom<M>::ORB;
    vector<int64_t> Mtx((size_t)ORB * ORB);
    for (int t = 0; t < 4; ++t) {
        const auto& p = g.P[t];
        for (int i = 0; i < ORB; ++i) {
            for (int j = 0; j < ORB; ++j) {
                int64_t X = (p.kind == 0) ? S[i * ORB + j] : Q[i * ORB + j];
                Mtx[(size_t)i * ORB + j] = g.C(p, i, j) + (int64_t)p.coeff * X;
            }
        }
        for (int i = 0; i < ORB; ++i)
            for (int j = i + 1; j < ORB; ++j)
                if (Mtx[(size_t)i * ORB + j] != Mtx[(size_t)j * ORB + i]) return false;
        long long tr = 0;
        for (int i = 0; i < ORB; ++i) {
            tr += Mtx[(size_t)i * ORB + i];
            for (int j = 0; j < ORB; ++j) {
                long long s = 0;
                for (int k = 0; k < ORB; ++k)
                    s += Mtx[(size_t)i * ORB + k] * Mtx[(size_t)k * ORB + j];
                if (s != (long long)p.lam * Mtx[(size_t)i * ORB + j]) return false;
            }
        }
        if (p.lam <= 0 || tr % p.lam) return false;
        if (tr / p.lam != p.rmax) return false;
    }
    return true;
}

template <int M>
static bool frame_ok(const Geom<M>& g, const int* idxs, int n, const int* Qd, const int* Sd, SearchMode mode,
                     bool allow_mate2) {
    constexpr int ORB = Geom<M>::ORB;
    vector<int8_t> Q((size_t)ORB * ORB, 0), S((size_t)ORB * ORB, 0);
    for (int a = 0; a < n; ++a)
        for (int b = 0; b < n; ++b) {
            Q[(size_t)idxs[a] * ORB + idxs[b]] = (int8_t)Qd[a * n + b];
            S[(size_t)idxs[a] * ORB + idxs[b]] = (int8_t)Sd[a * n + b];
        }
    if (!track_I_ids<M>(g, idxs, n, Q.data(), S.data(), allow_mate2)) return false;
    if (mode >= MODE_III && M == 7) {
        if (!rule_allows<M>(g, "arc_partner", idxs, n, Q.data())) return false;
        if (!rule_allows<M>(g, "star_cross", idxs, n, Q.data())) return false;
    }
    if (mode >= MODE_II && M == 7) {
        int A[kGE][kGE];
        vector<int64_t> Braw((size_t)n * n);
        const auto& ps = g.P[kProjSS];
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                int oa = idxs[i], ob = idxs[j];
                int64_t val = g.C(ps, oa, ob) + (int64_t)ps.coeff * (int64_t)S[(size_t)oa * ORB + ob];
                Braw[(size_t)i * n + j] = val;
                A[i][j] = mod7((int)val);
            }
        if (!r13_accept(A, n)) return false;
        if (mode >= MODE_III && !raw_mod7adic_accept(Braw.data(), n, true)) return false;
    }
    if (n == ORB) return idempotent_full<M>(g, Q.data(), S.data());
    return cd08_block<M>(g, idxs, n, Q.data(), S.data(), true);
}

// ---------------------------------------------------------------------------
// Search state, F_7 + Hensel parent info, and row generator.

struct F7Info {
    int n = 0;
    int rank = 0;
    int det7 = 1;
    int nfree = 0;
    int piv[16];
    int free_idx[64];
    int is_piv[64];
    int inv[16][16];
    int A[kGE][kGE];
    int kerN[64][64];    // nfree x n basis of ker_{F_7}(A)
    int kerP[64][16];    // packed kerN[fi][piv[a]] for contiguous dot products
    bool inv_ok = false;

    int Cx_raw[64];      // exact -G[x, placed[i]]
    int Cx[64];          // mod 7
    int diag_raw = 10;   // exact C(sS, x, x) = 10
    int diag = 3;        // mod 7
    int coeff = -4;
    int coeff_mod = 3;

    // Hensel mod-49 / mod-343 parent data (valid when hensel_ok is true).
    bool hensel_ok = false;
    bool has343 = false;
    int X1[16][16];
    int W49[64][16];
    int SF[64][64];
    int X2[16][16];
    int W343[64][16];
    int S343[64][64];

    // Precomputed Rank2_49 fast-check data on parent SF (k x k).
    int r_SF = 0;
    int spiv[2];
    int c1[64];
    int a2[64];
    int b2[64];
    int inv2[2][2];
};

template <int M>
struct State {
    using G = Geom<M>;
    static constexpr int ORB = G::ORB;
    const G* gm = nullptr;
    int n = 0;
    int placed[ORB]{};
    int8_t Q[ORB][ORB]{};
    int8_t S[ORB][ORB]{};
    int16_t esum[ORB][M]{};
    int16_t ssum[ORB][M]{};
    int16_t rows[ORB]{};
    uint8_t has2[ORB]{};
    int16_t dQ[ORB][ORB]{};
    int16_t rS[ORB][ORB]{};
    int8_t ecount[M]{};
    uint8_t inI[ORB]{};

    void reset() {
        const G* keep = gm;
        std::memset(this, 0, sizeof(*this));
        gm = keep;
    }

    void apply_pos(int x, const int8_t* qp, const int8_t* sp) {
        const G& g = *gm;
        int n0 = n;
        for (int i = 0; i < n0; ++i) {
            int w = placed[i];
            int q = qp[i];
            int s = sp[i];
            Q[x][w] = Q[w][x] = (int8_t)q;
            S[x][w] = S[w][x] = (int8_t)s;
        }
        for (int i = 0; i < n0; ++i) {
            int w = placed[i];
            int q = qp[i];
            int s = sp[i];
            int dq = 4 - g.Mq[x][w] - q;
            int rs = -(g.G[x][w] + s);
            for (int j = 0; j < n0; ++j) {
                int qv = qp[j];
                if (!qv) continue;
                int v = placed[j];
                int Qwv = Q[w][v];
                if (!Qwv) continue;
                dq -= qv * Qwv;
                rs -= sp[j] * (int)S[w][v];
            }
            dQ[x][w] = dQ[w][x] = (int16_t)dq;
            rS[x][w] = rS[w][x] = (int16_t)rs;
        }
        for (int i = 0; i < n0; ++i) {
            if (!qp[i]) continue;
            int w = placed[i];
            for (int j = i + 1; j < n0; ++j) {
                if (!qp[j]) continue;
                int w2 = placed[j];
                dQ[w][w2] = (int16_t)(dQ[w][w2] - qp[i] * qp[j]);
                dQ[w2][w] = dQ[w][w2];
                rS[w][w2] = (int16_t)(rS[w][w2] - sp[i] * sp[j]);
                rS[w2][w] = rS[w][w2];
            }
        }
        for (int i = 0; i < n0; ++i) {
            int w = placed[i];
            int q = qp[i];
            int s = sp[i];
            for (int t = 0; t < 2; ++t) {
                int e = g.lines[w][t];
                esum[x][e] = (int16_t)(esum[x][e] + q);
                ssum[x][e] = (int16_t)(ssum[x][e] + g.gv[e][w] * s);
            }
            for (int t = 0; t < 2; ++t) {
                int e = g.lines[x][t];
                esum[w][e] = (int16_t)(esum[w][e] + q);
                ssum[w][e] = (int16_t)(ssum[w][e] + g.gv[e][x] * s);
            }
            rows[w] = (int16_t)(rows[w] + q);
            if (q == 2) has2[w] = 1;
        }
        int sumq = 0, h2 = 0;
        for (int i = 0; i < n0; ++i) {
            sumq += qp[i];
            if (qp[i] == 2) h2 = 1;
        }
        rows[x] = (int16_t)sumq;
        has2[x] = (uint8_t)h2;
        for (int t = 0; t < 2; ++t) ecount[g.lines[x][t]] = (int8_t)(ecount[g.lines[x][t]] + 1);
        placed[n++] = x;
        inI[x] = 1;
    }

    void load_dense(const int* orbits, int n0, const int* Qd, const int* Sd) {
        reset();
        for (int i = 0; i < n0; ++i) {
            int8_t qp[64], sp[64];
            for (int j = 0; j < i; ++j) {
                qp[j] = (int8_t)Qd[i * n0 + j];
                sp[j] = (int8_t)Sd[i * n0 + j];
            }
            apply_pos(orbits[i], qp, sp);
        }
    }
};

static HierInfo compute_hier(const State<7>& st, SearchMode mode) {
    HierInfo h;
    if (mode != MODE_D1 || st.n < 12) return h;
    for (int i = 0; i < 12; ++i) {
        if (st.placed[i] != i) return h;
    }
    h.active = true;
    bool has_star = false;
    bool has_k1 = false;
    bool has_c4 = false;
    for (int i = 0; i < 12; ++i) {
        for (int j = i + 1; j < 12; ++j) {
            if ((i / 2) != (j / 2) && st.Q[i][j] == 2) has_star = true;
        }
    }
    for (int c = 0; c < 6; ++c) {
        if (st.Q[2 * c][2 * c + 1] == 1) has_k1 = true;
    }
    for (int a = 0; a < 12 && !has_c4; ++a) {
        for (int c = a + 1; c < 12 && !has_c4; ++c) {
            int common = 0;
            for (int b = 0; b < 12; ++b) {
                if (b == a || b == c) continue;
                if (st.Q[a][b] == 1 && st.Q[c][b] == 1) {
                    if (++common >= 2) {
                        has_c4 = true;
                        break;
                    }
                }
            }
        }
    }
    if (has_star) {
        h.tier = 0;
        h.no_c4 = false;
    } else if (has_k1) {
        h.tier = 1;
        h.no_c4 = false;  // MUST be false on single_arc!
    } else {
        h.tier = 2;
        h.no_c4 = !has_c4;
    }
    return h;
}

static void prepare_parent_proj(ParentProj& pp, const State<7>& st, int t) {
    const auto& g = *st.gm;
    const auto& p = g.P[t];
    int n = st.n;
    int64_t mat[ParentProj::MAXN * ParentProj::MAXN];
    for (int a = 0; a < n; ++a) {
        int oa = st.placed[a];
        for (int b = 0; b < n; ++b) {
            int ob = st.placed[b];
            int64_t X = (p.kind == 0) ? st.S[oa][ob] : st.Q[oa][ob];
            mat[a * n + b] = g.C(p, oa, ob) + (int64_t)p.coeff * X;
        }
    }
    pp.prepare_matrix(mat, n, p.rmax);
}

static void build_f7(const State<7>& st, int x, bool need_hensel, F7Info& f) {
    const auto& g = *st.gm;
    const auto& ps = g.P[kProjSS];
    f.n = st.n;
    f.rank = 0;
    f.det7 = 1;
    f.nfree = 0;
    f.inv_ok = false;
    f.hensel_ok = false;
    f.has343 = false;
    f.r_SF = 0;
    f.coeff = ps.coeff;
    f.coeff_mod = mod7(ps.coeff);
    f.diag_raw = g.C(ps, x, x);
    f.diag = mod7(f.diag_raw);
    int Braw[64][64];
    for (int i = 0; i < st.n; ++i) {
        f.is_piv[i] = 0;
        int oa = st.placed[i];
        f.Cx_raw[i] = g.C(ps, x, oa);
        f.Cx[i] = mod7(f.Cx_raw[i]);
        for (int j = 0; j < st.n; ++j) {
            int ob = st.placed[j];
            int v = g.C(ps, oa, ob) + ps.coeff * (int)st.S[oa][ob];
            Braw[i][j] = v;
            f.A[i][j] = mod7(v);
        }
    }
    GE ge = ge_mod7(f.A, st.n);
    f.rank = ge.rank;
    if (ge.rank <= 16) {
        for (int a = 0; a < ge.rank; ++a) {
            f.piv[a] = ge.piv[a];
            f.is_piv[ge.piv[a]] = 1;
        }
        for (int i = 0; i < st.n; ++i) {
            if (!f.is_piv[i]) f.free_idx[f.nfree++] = i;
        }
        // Build F_7 kernel basis kerN (nfree x n) and packed kerP (nfree x rank) directly from RREF ge.R.
        for (int fi = 0; fi < f.nfree; ++fi) {
            int fc = f.free_idx[fi];
            for (int j = 0; j < st.n; ++j) f.kerN[fi][j] = 0;
            f.kerN[fi][fc] = 1;
            for (int a = 0; a < ge.rank; ++a) {
                int kv = (ge.R[a][fc] == 0) ? 0 : (7 - ge.R[a][fc]);
                f.kerN[fi][f.piv[a]] = kv;
                f.kerP[fi][a] = kv;
            }
        }
        if (ge.rank == 11) {
            f.det7 = det_mod7_pp(f.A, f.piv, 11);
        } else if (ge.rank >= 12 && ge.rank <= 13) {
            f.inv_ok = invert_pp_det(f.A, f.piv, ge.rank, f.inv, &f.det7);
        }
    }

    // Build Hensel mod-49 / mod-343 parent tables when needed and rank in {12, 13}, k >= 1.
    if (need_hensel && f.inv_ok && (f.rank == 12 || f.rank == 13) && f.nfree >= 1) {
        int r = f.rank;
        int k = f.nfree;
        int Bpp[16][16];
        for (int i = 0; i < r; ++i)
            for (int j = 0; j < r; ++j) Bpp[i][j] = mod343(Braw[f.piv[i]][f.piv[j]]);
        bool do343 = (r == 13);
        hensel_lift_inv(Bpp, f.inv, r, f.X1, do343, f.X2);
        f.has343 = do343;

        int Bfp[64][16];
        for (int i = 0; i < k; ++i)
            for (int j = 0; j < r; ++j) Bfp[i][j] = mod343(Braw[f.free_idx[i]][f.piv[j]]);

        if (do343) {
            for (int i = 0; i < k; ++i) {
                for (int j = 0; j < r; ++j) {
                    int64_t s = 0;
                    for (int t = 0; t < r; ++t) s += (int64_t)Bfp[i][t] * f.X2[t][j];
                    f.W343[i][j] = mod343(s);
                    f.W49[i][j] = f.W343[i][j] % 49;
                }
            }
            for (int i = 0; i < k; ++i) {
                for (int j = 0; j < k; ++j) {
                    int64_t s = 0;
                    for (int t = 0; t < r; ++t) s += (int64_t)f.W343[i][t] * Bfp[j][t];
                    int v343 = mod343(Braw[f.free_idx[i]][f.free_idx[j]] - s);
                    f.S343[i][j] = v343;
                    int v49 = v343 % 49;
                    if (v49 % 7 != 0) {
                        std::fprintf(stderr, "parent S343 not div by 7\n");
                        std::abort();
                    }
                    f.SF[i][j] = v49 / 7;
                }
            }
        } else {
            for (int i = 0; i < k; ++i) {
                for (int j = 0; j < r; ++j) {
                    int64_t s = 0;
                    for (int t = 0; t < r; ++t) s += (int64_t)(Bfp[i][t] % 49) * f.X1[t][j];
                    f.W49[i][j] = mod49(s);
                }
            }
            for (int i = 0; i < k; ++i) {
                for (int j = 0; j < k; ++j) {
                    int64_t s = 0;
                    for (int t = 0; t < r; ++t) s += (int64_t)f.W49[i][t] * (Bfp[j][t] % 49);
                    int v49 = mod49(Braw[f.free_idx[i]][f.free_idx[j]] - s);
                    if (v49 % 7 != 0) {
                        std::fprintf(stderr, "parent S49 not div by 7\n");
                        std::abort();
                    }
                    f.SF[i][j] = v49 / 7;
                }
            }
        }

        // Precompute Rank2_49 fast-check decomposition of parent SF (k x k).
        int SFmat[kGE][kGE];
        for (int i = 0; i < k; ++i)
            for (int j = 0; j < k; ++j) SFmat[i][j] = f.SF[i][j];
        GE gs = ge_mod7(SFmat, k);
        f.r_SF = gs.rank;
        if (gs.rank == 1) {
            int p0 = gs.piv[0];
            f.spiv[0] = p0;
            int inv0 = kInv7[f.SF[p0][p0]];
            for (int i = 0; i < k; ++i) f.c1[i] = mod7(f.SF[i][p0] * inv0);
        } else if (gs.rank == 2) {
            int p0 = gs.piv[0], p1 = gs.piv[1];
            f.spiv[0] = p0;
            f.spiv[1] = p1;
            int a = f.SF[p0][p0], b = f.SF[p0][p1], d = f.SF[p1][p1];
            int det2 = mod7(a * d - b * b);
            int idet = kInv7[det2];
            f.inv2[0][0] = mod7(d * idet);
            f.inv2[0][1] = mod7(-b * idet);
            f.inv2[1][0] = f.inv2[0][1];
            f.inv2[1][1] = mod7(a * idet);
            for (int i = 0; i < k; ++i) {
                f.a2[i] = mod7(f.SF[i][p0] * f.inv2[0][0] + f.SF[i][p1] * f.inv2[1][0]);
                f.b2[i] = mod7(f.SF[i][p0] * f.inv2[0][1] + f.SF[i][p1] * f.inv2[1][1]);
            }
        }
        f.hensel_ok = true;
    }
}

static bool rank2_49_fast_ok(const F7Info& f, const int* s_xf, int s_xx) {
    int k = f.nfree;
    if (k + 1 < 3) return true;
    if (f.r_SF == 0) return true;
    if (f.r_SF > 2) return false;
    if (f.r_SF == 1) {
        int p0 = f.spiv[0];
        int vp0 = s_xf[p0];
        for (int i = 0; i < k; ++i) {
            if (s_xf[i] != mod7(f.c1[i] * vp0)) return false;
        }
        return true;
    }
    // f.r_SF == 2
    int p0 = f.spiv[0], p1 = f.spiv[1];
    int v0 = s_xf[p0], v1 = s_xf[p1];
    for (int i = 0; i < k; ++i) {
        if (s_xf[i] != mod7(f.a2[i] * v0 + f.b2[i] * v1)) return false;
    }
    int pred = mod7(v0 * (f.inv2[0][0] * v0 + f.inv2[0][1] * v1) +
                    v1 * (f.inv2[1][0] * v0 + f.inv2[1][1] * v1));
    return s_xx == pred;
}

static inline int col_entry_mod7(const F7Info& f, const Child<42>& row, int idx) {
    // f.Cx[idx] in 0..6, f.coeff_mod in 0..6, row.s[idx] in {-1, 0, 1} => sum in [1, 19].
    return (int)((unsigned)(f.Cx[idx] + 7 + f.coeff_mod * (int)row.s[idx]) % 7u);
}

// Reference full-GE mod-7 R13+Leg border check (used as fallback and by --verify-r13).
static bool r13_border_ref(const F7Info& f, const Child<42>& row) {
    int n = f.n;
    int B[kGE][kGE];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) B[i][j] = f.A[i][j];
    for (int i = 0; i < n; ++i) {
        int v = mod7(f.Cx[i] + f.coeff * (int)row.s[i]);
        B[i][n] = B[n][i] = v;
    }
    B[n][n] = f.diag;
    return r13_accept(B, n + 1);
}

// Fast exact mod-7 R13+Leg border check (O(1) / O(nfree*r) / O(r^2), handles rank 11, 12, 13).
static bool r13_border_fast(const F7Info& f, const Child<42>& row) {
    if (f.rank <= 10) return true;
    if (f.rank >= 14) return false;
    if (f.rank == 11) {
        if (f.det7 == 0) return r13_border_ref(f, row);
        // Symmetric A of rank 11:
        // - c in col(A) => rank(B) in {11, 12} < 13 => accept.
        // - c not in col(A) => rank(B) = 13 and det(B_{P',P'}) == -u^2 * det(A_{P,P}) (mod 7)
        //   for some u != 0 (u = k^T c). Since -1 is QNR mod 7, qr7(det(B)) == !qr7(det(A)).
        if (!qr7(f.det7)) return true;
        if (f.nfree == 0) return true;
        int cP[11];
        for (int a = 0; a < 11; ++a) cP[a] = col_entry_mod7(f, row, f.piv[a]);
        for (int fi = 0; fi < f.nfree; ++fi) {
            int acc = col_entry_mod7(f, row, f.free_idx[fi]);
            const int* kp = f.kerP[fi];
            for (int a = 0; a < 11; ++a) acc += kp[a] * cP[a];
            if ((unsigned)acc % 7u != 0u) return false;
        }
        return true;
    }
    if (!f.inv_ok) return r13_border_ref(f, row);
    // f.rank in {12, 13} and f.inv_ok.
    int r = f.rank;
    if (r == 13 && !qr7(f.det7)) return false;
    int cP[16];
    for (int a = 0; a < r; ++a) cP[a] = col_entry_mod7(f, row, f.piv[a]);
    for (int fi = 0; fi < f.nfree; ++fi) {
        int acc = col_entry_mod7(f, row, f.free_idx[fi]);
        const int* kp = f.kerP[fi];
        for (int a = 0; a < r; ++a) acc += kp[a] * cP[a];
        if ((unsigned)acc % 7u != 0u) return false;  // rank jumps by +2 to >= 14
    }
    int gram = 0;
    for (int a = 0; a < r; ++a) {
        int ca = cP[a];
        if (ca == 0) continue;
        gram += f.inv[a][a] * ca * ca;
        int sub = 0;
        for (int b = a + 1; b < r; ++b) sub += f.inv[a][b] * cP[b];
        gram += 2 * ca * sub;
    }
    int schur = (int)((unsigned)(f.diag + 7 - (int)((unsigned)gram % 7u)) % 7u);
    if (r == 13) return schur == 0;
    // r == 12
    if (schur == 0) return true;
    return qr7((int)((unsigned)(f.det7 * schur) % 7u));
}

static bool r13_border(const F7Info& f, const Child<42>& row) {
    bool fast = r13_border_fast(f, row);
    if (g_verify_r13) {
        ++g_verify_r13_calls;
        bool ref = r13_border_ref(f, row);
        if (fast != ref) {
            std::fprintf(stderr,
                         "VERIFY_R13_FAIL rank=%d n=%d nfree=%d det7=%d inv_ok=%d fast=%d ref=%d\n",
                         f.rank, f.n, f.nfree, f.det7, (int)f.inv_ok, (int)fast, (int)ref);
            std::abort();
        }
    }
    return fast;
}

// Exact mod-49 Leg49 + Rank2_49 (rk in {12, 13}) and mod-343 Val7_Odd (strictly rk == 13).
// Returns true if accepted; increments gstat.killed_leg49 or gstat.killed_val7 on rejection.
static bool hensel_border(const F7Info& f, const Child<42>& row) {
    if (!f.hensel_ok) return true;
    int r = f.rank;
    int k = f.nfree;
    int cP[16], cF[64];
    for (int a = 0; a < r; ++a) {
        int pi = f.piv[a];
        cP[a] = f.Cx_raw[pi] + f.coeff * (int)row.s[pi];
    }
    for (int i = 0; i < k; ++i) {
        int fi = f.free_idx[i];
        cF[i] = f.Cx_raw[fi] + f.coeff * (int)row.s[fi];
    }

    if (f.has343) {
        // r == 13, k >= 1: compute mod 343 (mod 49 derived from it).
        int t343[16];
        for (int a = 0; a < r; ++a) {
            int64_t s = 0;
            for (int b = 0; b < r; ++b) s += (int64_t)f.X2[a][b] * cP[b];
            t343[a] = mod343(s);
        }
        int64_t quad = 0;
        for (int a = 0; a < r; ++a) quad += (int64_t)cP[a] * t343[a];
        int d343 = mod343((int64_t)f.diag_raw - quad);
        if (d343 % 7 != 0) return true;

        // Diagonal Val7_Odd
        if ((d343 % 49 == 0) && (d343 != 0)) {
            ++gstat.killed_val7;
            return false;
        }
        int r343[64], s_xf[64];
        for (int i = 0; i < k; ++i) {
            int64_t s = 0;
            for (int a = 0; a < r; ++a) s += (int64_t)f.W343[i][a] * cP[a];
            int rv = mod343((int64_t)cF[i] - s);
            if (rv % 7 != 0) return true;
            r343[i] = rv;
            s_xf[i] = (rv % 49) / 7;
        }
        int s_xx = (d343 % 49) / 7;

        // Leg49
        int d2_arr[64];
        for (int i = 0; i < k; ++i) {
            int d2 = mod7(f.SF[i][i] * s_xx - s_xf[i] * s_xf[i]);
            if (d2 == 3 || d2 == 5 || d2 == 6) {
                ++gstat.killed_leg49;
                return false;
            }
            d2_arr[i] = d2;
        }
        // Rank2_49
        if (!rank2_49_fast_ok(f, s_xf, s_xx)) {
            ++gstat.killed_leg49;
            return false;
        }
        // Degenerate 2x2 Val7_Odd
        for (int i = 0; i < k; ++i) {
            if (d2_arr[i] != 0) continue;
            if (f.SF[i][i] == 0 && s_xf[i] == 0 && s_xx == 0) continue;
            int a, b;
            if (f.SF[i][i] != 0) {
                a = mod7(-s_xf[i]);
                b = f.SF[i][i];
            } else {
                a = s_xx;
                b = mod7(-s_xf[i]);
            }
            int q343 = mod343((int64_t)a * a * f.S343[i][i] +
                              2LL * a * b * r343[i] +
                              (int64_t)b * b * d343);
            if ((q343 % 49 == 0) && (q343 != 0)) {
                ++gstat.killed_val7;
                return false;
            }
        }
        return true;
    } else {
        // r == 12, k >= 1: Leg49 + Rank2_49 ONLY (Val7_Odd DISABLED!).
        int t49[16];
        for (int a = 0; a < r; ++a) {
            int64_t s = 0;
            for (int b = 0; b < r; ++b) s += (int64_t)f.X1[a][b] * cP[b];
            t49[a] = mod49(s);
        }
        int64_t quad = 0;
        for (int a = 0; a < r; ++a) quad += (int64_t)cP[a] * t49[a];
        int d49 = mod49((int64_t)f.diag_raw - quad);
        if (d49 % 7 != 0) return true;

        int s_xf[64];
        for (int i = 0; i < k; ++i) {
            int64_t s = 0;
            for (int a = 0; a < r; ++a) s += (int64_t)f.W49[i][a] * cP[a];
            int rv = mod49((int64_t)cF[i] - s);
            if (rv % 7 != 0) return true;
            s_xf[i] = rv / 7;
        }
        int s_xx = d49 / 7;

        for (int i = 0; i < k; ++i) {
            int d2 = mod7(f.SF[i][i] * s_xx - s_xf[i] * s_xf[i]);
            if (d2 == 3 || d2 == 5 || d2 == 6) {
                ++gstat.killed_leg49;
                return false;
            }
        }
        if (!rank2_49_fast_ok(f, s_xf, s_xx)) {
            ++gstat.killed_leg49;
            return false;
        }
        return true;
    }
}

// ---------------------------------------------------------------------------
// Pre-CD08 laws check (Track I + Mode III Lean laws + D1 hierarchy).

static bool laws_ok(const State<7>& st, int x, const Child<42>& row, bool mode3_laws,
                    const HierInfo& hier) {
    using G = Geom<7>;
    constexpr int ORB = G::ORB;
    const G& g = *st.gm;
    int pos_of[ORB];
    for (int i = 0; i < ORB; ++i) pos_of[i] = -1;
    for (int i = 0; i < st.n; ++i) pos_of[st.placed[i]] = i;
    auto q_of = [&](int orbit) -> int {
        int p = pos_of[orbit];
        return p < 0 ? 0 : row.q[p];
    };
    auto q_at = [&](int a, int b) -> int {
        if (a == x) return q_of(b);
        if (b == x) return q_of(a);
        return st.Q[a][b];
    };

    // Mode III / D1 elementary QuotientSystem counting inequalities: L3, L4, L5.
    if (mode3_laws) {
        int esx[7] = {};
        int ssx[7] = {};
        int rowsx = 0;
        bool has2x = false;
        for (int i = 0; i < st.n; ++i) {
            int w = st.placed[i];
            int q = row.q[i];
            int s = row.s[i];
            rowsx += q;
            if (q == 2) has2x = true;
            if (q) {
                for (int t = 0; t < 2; ++t) {
                    int e = g.lines[w][t];
                    esx[e] += q;
                    ssx[e] += g.gv[e][w] * s;
                }
            }
        }
        int unpl[7];
        for (int e = 0; e < 7; ++e) {
            int capx_e = 4 - 2 * g.E[e][x];
            // L3 post-check
            if (iabs(ssx[e]) > capx_e - esx[e]) return false;
            // L4 (x-line)
            unpl[e] = g.PER - (int)st.ecount[e] - g.E[e][x];
            int need = capx_e - esx[e];
            int sup = unpl[e] + ((unpl[e] > 0 && !has2x) ? 1 : 0);
            if (need > sup) return false;
        }
        // L3 + L4 (w-lines for e in edges[x])
        int ex0 = g.lines[x][0], ex1 = g.lines[x][1];
        for (int i = 0; i < st.n; ++i) {
            int w = st.placed[i];
            int q = row.q[i];
            int s = row.s[i];
            bool h2 = (st.has2[w] != 0) || (q == 2);
            for (int t = 0; t < 2; ++t) {
                int e = (t == 0) ? ex0 : ex1;
                int need = (4 - 2 * g.E[e][w]) - (int)st.esum[w][e] - q;
                int nss = (int)st.ssum[w][e] + g.gv[e][x] * s;
                if (iabs(nss) > need) return false;
                int sup = unpl[e] + ((unpl[e] > 0 && !h2) ? 1 : 0);
                if (need > sup) return false;
            }
        }
        // L5 (remaining degree / inner-product bounds)
        int Rx = g.ROWTOT - rowsx;
        int Rw[64];
        bool h2w[64];
        for (int i = 0; i < st.n; ++i) {
            int w = st.placed[i];
            int q = row.q[i];
            Rw[i] = g.ROWTOT - (int)st.rows[w] - q;
            h2w[i] = (st.has2[w] != 0) || (q == 2);
        }
        for (int i = 0; i < st.n; ++i) {
            int w = st.placed[i];
            int dq = 4 - g.Mq[x][w] - (int)row.q[i];
            for (int j = 0; j < st.n; ++j) {
                if (row.q[j]) dq -= (int)row.q[j] * (int)st.Q[st.placed[j]][w];
            }
            int b1 = Rx + (h2w[i] ? 0 : 2);
            int b2 = Rw[i] + (has2x ? 0 : 2);
            if (dq > (b1 < b2 ? b1 : b2)) return false;
        }
        for (int i = 0; i < st.n; ++i) {
            if (!row.q[i]) continue;
            int w = st.placed[i];
            int qi = row.q[i];
            for (int j = 0; j < st.n; ++j) {
                if (j == i) continue;
                int w2 = st.placed[j];
                int dq = (int)st.dQ[w][w2] - qi * (int)row.q[j];
                int b1 = Rw[i] + (h2w[j] ? 0 : 2);
                int b2 = Rw[j] + (h2w[i] ? 0 : 2);
                if (dq > (b1 < b2 ? b1 : b2)) return false;
            }
        }
    }

    // D1 hierarchy checks for x >= 12.
    if (hier.active && x >= 12) {
        if (hier.tier >= 1) {
            for (int i = 0; i < st.n; ++i) {
                if (row.q[i] == 2 && g.Mq[x][st.placed[i]] == 1) return false;
            }
        }
        if (hier.tier >= 2) {
            int mx = x ^ 1;
            if (st.inI[mx] && q_of(mx) == 1) return false;
        }
        if (hier.no_c4) {
            for (int t = 0; t < 2; ++t) {
                int v = g.lines[x][t];
                if (v == 0) continue;
                int u[12], nu = 0;
                for (int k = 0; k < g.non[v]; ++k) {
                    int w = g.on[v][k];
                    if (st.inI[w] && q_of(w) == 1) u[nu++] = w;
                }
                if (nu >= 2) {
                    for (int a = 0; a < nu; ++a) {
                        for (int b = a + 1; b < nu; ++b) {
                            int u1 = u[a], u2 = u[b];
                            for (int k = 0; k < g.non[v]; ++k) {
                                int z = g.on[v][k];
                                if (!st.inI[z] || z == u1 || z == u2) continue;
                                if (st.Q[u1][z] == 1 && st.Q[u2][z] == 1) return false;
                            }
                        }
                    }
                }
            }
        }
    }

    int partner[ORB];
    for (int i = 0; i < ORB; ++i) partner[i] = -2;
    for (int i = 0; i < st.n; ++i) {
        int o = st.placed[i];
        int p = -1;
        for (int j = 0; j < st.n; ++j)
            if (st.Q[o][st.placed[j]] == 2) p = st.placed[j];
        if (q_of(o) == 2) p = x;
        partner[o] = p;
    }
    int px = -1;
    for (int i = 0; i < st.n; ++i)
        if (row.q[i] == 2) px = st.placed[i];
    partner[x] = px;

    int nodes_n = st.n + 1;
    int nodes[64];
    for (int i = 0; i < st.n; ++i) nodes[i] = st.placed[i];
    nodes[st.n] = x;

    // Mode III pre-CD08 Lean laws: Z2SingleArc.arc_partner and Z2BaseAB.a1_star_cross.
    if (mode3_laws) {
        for (int i = 0; i < nodes_n; ++i) {
            int o = nodes[i];
            int p = partner[o];
            if (p < 0) continue;
            int mo = o ^ 1;
            bool mo_in = (mo == x || st.inI[mo]);
            if (mo_in && q_at(o, mo) == 1 && g.Mq[o][p] != 0) return false;
            if (g.Mq[o][p] == 1 && mo_in && q_at(p, mo) != 0) return false;
        }
    }

    // Track I: A3
    for (int i = 0; i < nodes_n; ++i) {
        int o = nodes[i];
        int p = partner[o];
        if (p < 0) continue;
        for (int j = 0; j < nodes_n; ++j) {
            int w = nodes[j];
            if (q_at(w, o) == 1 && q_at(w, p) == 1) {
                int wp = partner[w];
                if (wp < 0) continue;
                if (q_at(wp, o) != 0 || q_at(wp, p) != 0) return false;
            }
        }
    }
    // Track I: arc
    for (int i = 0; i < nodes_n; ++i) {
        int o = nodes[i];
        int mo = o ^ 1;
        if (mo != x && !st.inI[mo]) continue;
        if (q_at(o, mo) != 1) continue;
        for (int j = 0; j < nodes_n; ++j) {
            int w = nodes[j];
            if (g.Mq[o][w] == 1 && q_at(o, w) * q_at(mo, w) != 0) return false;
        }
    }

    int done[2], nd = 0;
    for (int t = 0; t < 2; ++t) {
        int e = g.lines[x][t];
        if (st.ecount[e] + 1 == g.PER) done[nd++] = e;
    }
    if (!nd) return true;

    for (int di = 0; di < nd; ++di) {
        int e = done[di];
        int line[32], L = 0;
        for (int t = 0; t < g.non[e]; ++t) {
            int o = g.on[e][t];
            if (st.inI[o] || o == x) line[L++] = o;
        }
        if (L != g.PER) return false;
        int off = 0;
        for (int t = 0; t < L; ++t) {
            int o = line[t];
            int p = partner[o];
            bool on = false;
            if (p >= 0)
                for (int u = 0; u < L; ++u)
                    if (line[u] == p) on = true;
            if (p < 0 || !on) ++off;
        }
        if (off == 2) return false;
        int nc[ORB] = {};
        int nb0[ORB], nb1[ORB];
        for (int t = 0; t < L; ++t) {
            int o = line[t];
            for (int u = 0; u < L; ++u) {
                int w = line[u];
                if (w != o && q_at(o, w) == 1) {
                    if (nc[o] == 0) nb0[o] = w;
                    else if (nc[o] == 1) nb1[o] = w;
                    ++nc[o];
                }
            }
        }
        bool seen[ORB] = {};
        for (int t = 0; t < L; ++t) {
            int o = line[t];
            if (seen[o] || nc[o] != 2) continue;
            int clen = 1;
            seen[o] = true;
            int prev = o, cur = nb0[o];
            bool good = true;
            int guard = 0;
            while (cur != o) {
                if (seen[cur] || nc[cur] != 2) {
                    good = false;
                    break;
                }
                seen[cur] = true;
                ++clen;
                int a = nb0[cur], b = nb1[cur];
                int nxt = (a != prev) ? a : b;
                prev = cur;
                cur = nxt;
                if (++guard > g.PER) {
                    good = false;
                    break;
                }
            }
            if (good && (clen & 1)) return false;
        }
    }

    // Track I: block-union 3 (m == 7).
    bool inext[ORB];
    for (int i = 0; i < ORB; ++i) inext[i] = st.inI[i];
    inext[x] = true;
    for (int di = 0; di < nd; ++di) {
        int e = done[di];
        int bases[6], nb = 0;
        for (int j = 0; j < 7; ++j) {
            if (j == e) continue;
            int a = e < j ? e : j, b = e < j ? j : e;
            bases[nb++] = g.cidx[a][b];
        }
        int xb = x / 2;
        for (int i0 = 0; i0 < nb; ++i0)
            for (int i1 = i0 + 1; i1 < nb; ++i1)
                for (int i2 = i1 + 1; i2 < nb; ++i2) {
                    int cs[3] = {bases[i0], bases[i1], bases[i2]};
                    if (cs[0] != xb && cs[1] != xb && cs[2] != xb) continue;
                    int orbs[6];
                    for (int t = 0; t < 3; ++t) {
                        orbs[2 * t] = 2 * cs[t];
                        orbs[2 * t + 1] = 2 * cs[t] + 1;
                    }
                    bool all = true;
                    for (int t = 0; t < 6; ++t)
                        if (!inext[orbs[t]]) all = false;
                    if (!all) continue;
                    bool inside[ORB] = {};
                    for (int t = 0; t < 6; ++t) inside[orbs[t]] = true;
                    bool closed = true;
                    for (int t = 0; t < 6 && closed; ++t) {
                        int o = orbs[t];
                        for (int i = 0; i < st.n; ++i) {
                            int w = st.placed[i];
                            if (!inside[w] && q_at(o, w) > 0) {
                                closed = false;
                                break;
                            }
                        }
                        if (closed && !inside[x] && q_at(o, x) > 0) closed = false;
                    }
                    if (closed) return false;
                }
    }
    return true;
}

// ---------------------------------------------------------------------------
// ---------------------------------------------------------------------------
// Orderings (note73, tri, dyn_tri_after) and Line-0 Signed Action Group (92,160).

template <int M>
static vector<int> note73_order(const Geom<M>& g) {
    vector<int> ord;
    bool used[Geom<M>::NB] = {};
    for (int j = 1; j < M; ++j) used[g.cidx[0][j]] = true;
    auto emit_pair = [&](int a, int b) {
        if (a > b) std::swap(a, b);
        int c = g.cidx[a][b];
        ord.push_back(2 * c);
        ord.push_back(2 * c + 1);
        used[c] = true;
    };
    for (int j = 2; j < M; ++j) emit_pair(1, j);
    for (int i = 0; i < M; ++i)
        for (int j = i + 1; j < M; ++j)
            if (!used[g.cidx[i][j]]) emit_pair(i, j);
    return ord;
}

static vector<int> tri_order(const Geom<7>& g) {
    vector<int> ord;
    bool used[Geom<7>::NB] = {};
    for (int j = 1; j < 7; ++j) used[g.cidx[0][j]] = true;
    auto emit_pair = [&](int a, int b) {
        if (a > b) std::swap(a, b);
        int c = g.cidx[a][b];
        if (used[c]) return;
        ord.push_back(2 * c);
        ord.push_back(2 * c + 1);
        used[c] = true;
    };
    emit_pair(1, 2);
    emit_pair(1, 3);
    emit_pair(2, 3);
    emit_pair(1, 4);
    emit_pair(2, 4);
    emit_pair(1, 5);
    emit_pair(2, 5);
    emit_pair(1, 6);
    emit_pair(2, 6);
    for (int i = 1; i < 7; ++i)
        for (int j = i + 1; j < 7; ++j) emit_pair(i, j);
    return ord;
}

static vector<int> dyn_tri_after(const Geom<7>& g, int x0) {
    int c0 = x0 / 2;
    int a = g.bi[c0], b = g.bj[c0];
    vector<int> ord;
    ord.reserve(29);
    bool used[Geom<7>::NB] = {};
    for (int j = 1; j < 7; ++j) used[g.cidx[0][j]] = true;
    used[c0] = true;
    ord.push_back(x0 ^ 1);
    auto emit_pair = [&](int u, int v) {
        if (u > v) std::swap(u, v);
        int c = g.cidx[u][v];
        if (used[c]) return;
        ord.push_back(2 * c);
        ord.push_back(2 * c + 1);
        used[c] = true;
    };
    for (int v = 1; v <= 6; ++v) {
        if (v == a || v == b) continue;
        emit_pair(a, v);
        emit_pair(b, v);
    }
    for (int i = 1; i <= 6; ++i)
        for (int j = i + 1; j <= 6; ++j) emit_pair(i, j);
    return ord;
}

struct GroupElem {
    uint8_t o[42];
    int8_t eta[42];
};

static GroupElem make_group_elem(const Geom<7>& g, const int pi[7], int fl) {
    GroupElem ge{};
    int s[7];
    for (int i = 0; i < 7; ++i) s[i] = ((fl >> i) & 1) ? -1 : 1;
    for (int c = 0; c < Geom<7>::NB; ++c) {
        int i = g.bi[c], j = g.bj[c];
        int a = pi[i], b = pi[j];
        int cp, u, v, up, vp;
        if (a < b) {
            cp = g.cidx[a][b];
            u = s[i];
            v = s[j];
            up = s[i];
            vp = -s[j];
        } else {
            cp = g.cidx[b][a];
            u = s[j];
            v = s[i];
            up = -s[j];
            vp = s[i];
        }
        if (u == v) {
            ge.o[2 * c] = (uint8_t)(2 * cp);
            ge.eta[2 * c] = (int8_t)u;
        } else {
            ge.o[2 * c] = (uint8_t)(2 * cp + 1);
            ge.eta[2 * c] = (int8_t)u;
        }
        if (up == vp) {
            ge.o[2 * c + 1] = (uint8_t)(2 * cp);
            ge.eta[2 * c + 1] = (int8_t)up;
        } else {
            ge.o[2 * c + 1] = (uint8_t)(2 * cp + 1);
            ge.eta[2 * c + 1] = (int8_t)up;
        }
    }
    return ge;
}

static vector<GroupElem> build_stab_r0(const State<7>& st) {
    const auto& g = *st.gm;
    vector<GroupElem> stab;
    int pi[7] = {0, 1, 2, 3, 4, 5, 6};
    do {
        for (int fl = 0; fl < 128; ++fl) {
            int s0 = (fl & 1) ? -1 : 1;
            uint8_t o0[12];
            int8_t e0[12];
            for (int j = 1; j <= 6; ++j) {
                int c = g.cidx[0][j];
                int sj = ((fl >> j) & 1) ? -1 : 1;
                int cp = g.cidx[0][pi[j]];
                if (s0 == sj) {
                    o0[2 * c] = (uint8_t)(2 * cp);
                    o0[2 * c + 1] = (uint8_t)(2 * cp + 1);
                } else {
                    o0[2 * c] = (uint8_t)(2 * cp + 1);
                    o0[2 * c + 1] = (uint8_t)(2 * cp);
                }
                e0[2 * c] = (int8_t)s0;
                e0[2 * c + 1] = (int8_t)s0;
            }
            bool ok = true;
            for (int i = 0; i < 12 && ok; ++i) {
                int oi = o0[i];
                for (int j = i + 1; j < 12; ++j) {
                    int oj = o0[j];
                    if (st.Q[oi][oj] != st.Q[i][j] ||
                        (int)e0[i] * (int)e0[j] * (int)st.S[oi][oj] != (int)st.S[i][j]) {
                        ok = false;
                        break;
                    }
                }
            }
            if (ok) stab.push_back(make_group_elem(g, pi, fl));
        }
    } while (std::next_permutation(pi + 1, pi + 7));
    return stab;
}

static vector<Child<42>> reduce_by(const vector<Child<42>>& children, const vector<GroupElem>& Mgrp,
                                   const int* placed, int n, int x) {
    if (children.size() <= 1 || Mgrp.size() <= 1) return children;
    using Key = array<int8_t, 84>;
    set<Key> seen;
    vector<Child<42>> out;
    out.reserve(children.size());
    for (const auto& ch : children) {
        Key best{};
        bool have = false;
        for (const auto& g : Mgrp) {
            Key k{};
            int ex = g.eta[x];
            for (int i = 0; i < n; ++i) {
                int w = placed[i];
                int gw = g.o[w];
                k[gw] = ch.q[i];
                k[42 + gw] = (int8_t)(ex * (int)g.eta[w] * (int)ch.s[i]);
            }
            if (!have || k < best) {
                best = k;
                have = true;
            }
        }
        if (seen.insert(best).second) {
            out.push_back(ch);
        }
    }
    return out;
}

// ---------------------------------------------------------------------------
// Node expansion and DFS search.

struct RootOut {
    uint64_t nodes = 0;
    uint64_t surv = 0;
    uint64_t hash = 0;
    int maxd = 0;
    uint64_t hist[8] = {};
};

static void hash_node(int depth, int xorb, bool terminal, int n, const vector<Child<42>>& accepted,
                      RootOut& out) {
    uint64_t h = mix64(static_cast<uint64_t>(depth) + 1);
    h = mix64(h ^ static_cast<uint64_t>(xorb + 2));
    if (!terminal) {
        for (const auto& row : accepted) {
            h = mix64(h ^ 0xA5A5A5A5A5A5A5A5ULL);
            for (int i = 0; i < n; ++i) {
                h = mix64(h ^ static_cast<uint64_t>(row.q[i] + 9));
                h = mix64(h ^ static_cast<uint64_t>(row.s[i] + 9));
            }
        }
    }
    out.hash ^= h;
}

// ---------------------------------------------------------------------------
// I/O helpers, selftest, controls, and search driver.

static void emit_root(int id, const RootOut& o) {
    std::printf("R %d %llu %d %llu %llu", id, (unsigned long long)o.nodes, o.maxd,
                (unsigned long long)o.surv, (unsigned long long)o.hash);
    for (int i = 0; i < 8; ++i) std::printf(" %llu", (unsigned long long)o.hist[i]);
    std::printf("\n");
}

static vector<string> tokenize(const string& path) {
    std::ifstream in(path);
    if (!in) {
        std::fprintf(stderr, "cannot open %s\n", path.c_str());
        std::exit(1);
    }
    vector<string> t;
    string line;
    while (std::getline(in, line)) {
        size_t p = 0;
        while (p < line.size() && std::isspace(static_cast<unsigned char>(line[p]))) ++p;
        if (p >= line.size() || line[p] == '#') continue;
        std::stringstream ss(line);
        string w;
        while (ss >> w) t.push_back(w);
    }
    return t;
}

// Exact stack arithmetic for ParentProj. GMP remains the fallback when a value
// does not fit in signed __int128. No floating-point operations.

enum DivKind { DIV_OK = 0, DIV_INEXACT = 1, DIV_OVERFLOW = 2, DIV_ZERO = 3 };

struct I256 {
    uint64_t l[4];
};

static bool i128_is_min(__int128 x) {
    return (unsigned __int128)x == ((unsigned __int128)1 << 127);
}

static int bitlen_i128(__int128 x) {
    if (x == 0) return 0;
    unsigned __int128 u = (unsigned __int128)x;
    if (x < 0) u = ~u + 1;
    if (u >> 64) return 128 - __builtin_clzll((uint64_t)(u >> 64));
    return 64 - __builtin_clzll((uint64_t)u);
}

static void note_i128(__int128 z) {
    int b = bitlen_i128(z);
    if ((uint64_t)b > gstat.max_bits) gstat.max_bits = (uint64_t)b;
}

static bool i128_is_i64(__int128 x) {
    return x >= (__int128)INT64_MIN && x <= (__int128)INT64_MAX;
}

static I256 i256_from_i128(__int128 x) {
    I256 r;
    unsigned __int128 u = (unsigned __int128)x;
    r.l[0] = (uint64_t)u;
    r.l[1] = (uint64_t)(u >> 64);
    uint64_t fill = (x < 0) ? ~0ULL : 0ULL;
    r.l[2] = fill;
    r.l[3] = fill;
    return r;
}

static bool i256_to_i128(const I256& a, __int128& out) {
    unsigned __int128 lo = (unsigned __int128)a.l[0] | ((unsigned __int128)a.l[1] << 64);
    unsigned __int128 hi = (unsigned __int128)a.l[2] | ((unsigned __int128)a.l[3] << 64);
    unsigned __int128 sign = (lo >> 127) ? ~(unsigned __int128)0 : 0;
    if (hi != sign) return false;
    out = (__int128)lo;
    return true;
}

static bool i256_is_zero(const I256& a) {
    return a.l[0] == 0 && a.l[1] == 0 && a.l[2] == 0 && a.l[3] == 0;
}

static I256 i256_neg(I256 a) {
    I256 r;
    unsigned __int128 c = 1;
    for (int i = 0; i < 4; ++i) {
        c += (unsigned __int128)(~a.l[i]);
        r.l[i] = (uint64_t)c;
        c >>= 64;
    }
    return r;
}

static I256 i256_add(I256 a, I256 b) {
    I256 r;
    unsigned __int128 c = 0;
    for (int i = 0; i < 4; ++i) {
        c += (unsigned __int128)a.l[i] + b.l[i];
        r.l[i] = (uint64_t)c;
        c >>= 64;
    }
    return r;
}

static I256 i256_sub(I256 a, I256 b) { return i256_add(a, i256_neg(b)); }

static int i256_sgn(const I256& a) {
    if (i256_is_zero(a)) return 0;
    return (a.l[3] >> 63) ? -1 : 1;
}

static int bitlen_i256_abs(I256 a) {
    if (a.l[3] >> 63) a = i256_neg(a);
    if (a.l[3]) return 192 + (64 - __builtin_clzll(a.l[3]));
    if (a.l[2]) return 128 + (64 - __builtin_clzll(a.l[2]));
    if (a.l[1]) return 64 + (64 - __builtin_clzll(a.l[1]));
    if (a.l[0]) return 64 - __builtin_clzll(a.l[0]);
    return 0;
}

static void note_i256(const I256& a) {
    __int128 n;
    if (i256_to_i128(a, n)) {
        note_i128(n);
        return;
    }
    int b = bitlen_i256_abs(a);
    if ((uint64_t)b > gstat.max_bits) gstat.max_bits = (uint64_t)b;
}

static I256 i256_mul_i128(__int128 a, __int128 b) {
    unsigned __int128 ua = (unsigned __int128)a;
    unsigned __int128 ub = (unsigned __int128)b;
    bool neg = ((ua >> 127) ^ (ub >> 127)) != 0;
    if (ua >> 127) ua = ~ua + 1;
    if (ub >> 127) ub = ~ub + 1;
    uint64_t a0 = (uint64_t)ua, a1 = (uint64_t)(ua >> 64);
    uint64_t b0 = (uint64_t)ub, b1 = (uint64_t)(ub >> 64);
    unsigned __int128 p00 = (unsigned __int128)a0 * b0;
    unsigned __int128 p01 = (unsigned __int128)a0 * b1;
    unsigned __int128 p10 = (unsigned __int128)a1 * b0;
    unsigned __int128 p11 = (unsigned __int128)a1 * b1;
    I256 r{};
    r.l[0] = (uint64_t)p00;
    unsigned __int128 c = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    r.l[1] = (uint64_t)c;
    c = (c >> 64) + (p01 >> 64) + (p10 >> 64) + (uint64_t)p11;
    r.l[2] = (uint64_t)c;
    c = (c >> 64) + (p11 >> 64);
    r.l[3] = (uint64_t)c;
    if (neg) r = i256_neg(r);
    return r;
}

// Multiply by a signed 64-bit factor. Aborts if the product does not fit in 256 bits.
static I256 i256_mul_i64(I256 a, int64_t b) {
    if (b == 0 || i256_is_zero(a)) return I256{};
    bool neg = ((a.l[3] >> 63) != 0) ^ (b < 0);
    if (a.l[3] >> 63) a = i256_neg(a);
    uint64_t m;
    if (b >= 0) m = (uint64_t)b;
    else if (b == INT64_MIN) m = 1ULL << 63;
    else m = (uint64_t)(-b);
    unsigned __int128 c = 0;
    I256 r{};
    for (int i = 0; i < 4; ++i) {
        c += (unsigned __int128)a.l[i] * m;
        r.l[i] = (uint64_t)c;
        c >>= 64;
    }
    if (c != 0) {
        std::fprintf(stderr, "i256 mul overflow\n");
        std::abort();
    }
    if (neg) r = i256_neg(r);
    return r;
}

static bool divmod_256_128(const uint64_t u_in[4], uint64_t v0, uint64_t v1, uint64_t q[3], uint64_t& r0,
                            uint64_t& r1) {
    if (v0 == 0 && v1 == 0) return false;
    if (v1 == 0) {
        unsigned __int128 rem = 0;
        uint64_t qq[4];
        uint64_t u[4] = {u_in[0], u_in[1], u_in[2], u_in[3]};
        for (int i = 3; i >= 0; --i) {
            rem = (rem << 64) | u[i];
            qq[i] = (uint64_t)(rem / v0);
            rem %= v0;
        }
        if (qq[3] != 0) return false;
        q[0] = qq[0];
        q[1] = qq[1];
        q[2] = qq[2];
        r0 = (uint64_t)rem;
        r1 = 0;
        return true;
    }
    int s = __builtin_clzll(v1);
    uint64_t u[4] = {u_in[0], u_in[1], u_in[2], u_in[3]};
    uint64_t vn0, vn1, un[5];
    if (s == 0) {
        vn0 = v0;
        vn1 = v1;
        un[0] = u[0];
        un[1] = u[1];
        un[2] = u[2];
        un[3] = u[3];
        un[4] = 0;
    } else {
        int rs = 64 - s;
        vn0 = v0 << s;
        vn1 = (v1 << s) | (v0 >> rs);
        un[0] = u[0] << s;
        un[1] = (u[1] << s) | (u[0] >> rs);
        un[2] = (u[2] << s) | (u[1] >> rs);
        un[3] = (u[3] << s) | (u[2] >> rs);
        un[4] = u[3] >> rs;
    }
    for (int j = 2; j >= 0; --j) {
        if (un[j + 2] > vn1) return false;
        unsigned __int128 numer = ((unsigned __int128)un[j + 2] << 64) | un[j + 1];
        unsigned __int128 qhat, rhat;
        if (un[j + 2] == vn1) {
            qhat = ~0ULL;
            rhat = numer - qhat * vn1;
        } else {
            qhat = numer / vn1;
            rhat = numer % vn1;
        }
        while (true) {
            if (rhat > ~0ULL) break;
            unsigned __int128 lhs = qhat * vn0;
            unsigned __int128 rhs = (rhat << 64) | un[j];
            if (lhs <= rhs) break;
            qhat -= 1;
            rhat += vn1;
        }
        unsigned __int128 p0 = qhat * vn0;
        unsigned __int128 p1 = qhat * vn1;
        uint64_t m0 = (uint64_t)p0;
        unsigned __int128 mid = (p0 >> 64) + (uint64_t)p1;
        uint64_t m1 = (uint64_t)mid;
        uint64_t m2 = (uint64_t)((mid >> 64) + (p1 >> 64));
        uint64_t dest[3] = {un[j], un[j + 1], un[j + 2]};
        uint64_t subs[3] = {m0, m1, m2};
        uint64_t borrow = 0;
        for (int t = 0; t < 3; ++t) {
            unsigned __int128 need = (unsigned __int128)subs[t] + borrow;
            if ((unsigned __int128)dest[t] < need) {
                dest[t] = (uint64_t)((unsigned __int128)dest[t] - need);
                borrow = 1;
            } else {
                dest[t] = (uint64_t)((unsigned __int128)dest[t] - need);
                borrow = 0;
            }
        }
        un[j] = dest[0];
        un[j + 1] = dest[1];
        un[j + 2] = dest[2];
        if (borrow) {
            qhat -= 1;
            unsigned __int128 carry = (unsigned __int128)un[j] + vn0;
            un[j] = (uint64_t)carry;
            carry >>= 64;
            carry += (unsigned __int128)un[j + 1] + vn1;
            un[j + 1] = (uint64_t)carry;
            carry >>= 64;
            un[j + 2] = (uint64_t)(un[j + 2] + carry);
        }
        q[j] = (uint64_t)qhat;
    }
    if (s == 0) {
        r0 = un[0];
        r1 = un[1];
    } else {
        int rs = 64 - s;
        r0 = (un[0] >> s) | (un[1] << rs);
        r1 = (un[1] >> s) | (un[2] << rs);
    }
    return true;
}

static DivKind i256_div_exact(I256 n, __int128 d, __int128& q_out) {
    if (d == 0 || i128_is_min(d)) return d == 0 ? DIV_ZERO : DIV_OVERFLOW;
    __int128 n128;
    if (i256_to_i128(n, n128)) {
        __int128 q = n128 / d;
        if ((__int128)((unsigned __int128)q * (unsigned __int128)d) != n128) return DIV_INEXACT;
        q_out = q;
        return DIV_OK;
    }
    bool nneg = (n.l[3] >> 63) != 0;
    bool dneg = d < 0;
    I256 un = nneg ? i256_neg(n) : n;
    unsigned __int128 ud = dneg ? (unsigned __int128)(-d) : (unsigned __int128)d;
    uint64_t u[4] = {un.l[0], un.l[1], un.l[2], un.l[3]};
    uint64_t q[3], r0, r1;
    if (!divmod_256_128(u, (uint64_t)ud, (uint64_t)(ud >> 64), q, r0, r1)) return DIV_OVERFLOW;
    if (r0 || r1) return DIV_INEXACT;
    if (q[2] != 0) return DIV_OVERFLOW;
    unsigned __int128 uq = (unsigned __int128)q[0] | ((unsigned __int128)q[1] << 64);
    if (uq >= ((unsigned __int128)1 << 127)) return DIV_OVERFLOW;
    __int128 qv = (__int128)uq;
    if ((nneg ^ dneg) && uq != 0) qv = -qv;
    q_out = qv;
    return DIV_OK;
}

static inline DivKind bareiss_quot(__int128 pivot, __int128 aij, __int128 aik, __int128 akj, __int128 prev,
                                   __int128& quot) {
    if (prev == 0) return DIV_ZERO;
    if (aij == 0 && (aik == 0 || akj == 0)) {
        quot = 0;
        return DIV_OK;
    }
    if (i128_is_i64(pivot) && i128_is_i64(aij) && i128_is_i64(aik) && i128_is_i64(akj) && i128_is_i64(prev)) {
        __int128 p1 = (__int128)(int64_t)pivot * (__int128)(int64_t)aij;
        __int128 p2 = (__int128)(int64_t)aik * (__int128)(int64_t)akj;
        __int128 num;
        if (!__builtin_sub_overflow(p1, p2, &num)) {
            if (prev == 1) {
                quot = num;
                return DIV_OK;
            }
            if (i128_is_i64(num)) {
                int64_t n64 = (int64_t)num;
                int64_t d64 = (int64_t)prev;
                if (!(n64 == INT64_MIN && d64 == -1)) {
                    int64_t q64 = n64 / d64;
                    if (q64 * d64 != n64) return DIV_INEXACT;
                    quot = (__int128)q64;
                    return DIV_OK;
                }
            }
            __int128 q = num / prev;
            if ((__int128)((unsigned __int128)q * (unsigned __int128)prev) != num) return DIV_INEXACT;
            quot = q;
            return DIV_OK;
        }
    }
    I256 num = i256_sub(i256_mul_i128(pivot, aij), i256_mul_i128(aik, akj));
    return i256_div_exact(num, prev, quot);
}

static __int128 igcd128(__int128 a, __int128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        __int128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static inline DivKind apply_quot(__int128 pivot, __int128 aij, __int128 aik, __int128 akj, __int128 prev,
                                 __int128& quot) {
    DivKind dk = bareiss_quot(pivot, aij, aik, akj, prev, quot);
    if (dk == DIV_INEXACT || dk == DIV_ZERO) {
        std::fprintf(stderr, "i128 exact div failed\n");
        std::abort();
    }
    return dk;
}

static PrepStatus prepare_i128_impl(ParentProj& pp, const int64_t* M) {
    pp.use_i128 = false;
    pp.child_bits = 0;
    const int n = pp.n;
    const int rmax = pp.rmax;
    pp.rP = 0;
    pp.nF = 0;
    __int128 work[ParentProj::MAXN][ParentProj::MAXN];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) work[i][j] = (__int128)M[i * n + j];
    __int128 prev = 1;
    for (int k = 0; k < n; ++k) {
        __int128 diag = work[k][k];
        if (diag < 0) return PREP_REJECT;
        if (diag == 0) {
            for (int j = k + 1; j < n; ++j)
                if (work[k][j] != 0) return PREP_REJECT;
            pp.F[pp.nF++] = k;
            continue;
        }
        if (pp.rP + 1 > rmax) return PREP_REJECT;
        pp.minors128[pp.rP] = diag;
        pp.P[pp.rP++] = k;
        note_i128(diag);
        __int128 pivot = diag;
        if (k + 1 < n) {
            for (int i = k + 1; i < n; ++i) {
                for (int j = i; j < n; ++j) {
                    __int128 quot = 0;
                    if (apply_quot(pivot, work[i][j], work[i][k], work[k][j], prev, quot) == DIV_OVERFLOW)
                        return PREP_OVERFLOW;
                    work[i][j] = quot;
                    if (i != j) work[j][i] = quot;
                    note_i128(quot);
                }
            }
        }
        prev = pivot;
    }
    if (bitlen_i128(prev) > 126) return PREP_OVERFLOW;
    pp.D128 = prev;
    note_i128(prev);
    if (pp.rP == 0) {
        pp.child_bits = bitlen_i128(pp.D128);
        pp.use_i128 = true;
        pp.parent_ok = true;
        return PREP_OK;
    }
    int r = pp.rP;
    __int128 aug[ParentProj::MAXR][2 * ParentProj::MAXR];
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j < r; ++j) {
            aug[i][j] = (__int128)M[pp.P[i] * n + pp.P[j]];
            aug[i][r + j] = (i == j) ? 1 : 0;
        }
    }
    prev = 1;
    for (int k = 0; k < r; ++k) {
        if (aug[k][k] <= 0) {
            std::fprintf(stderr, "adjugate non-positive pivot at k=%d\n", k);
            std::abort();
        }
        __int128 pivot = aug[k][k];
        note_i128(pivot);
        for (int i = 0; i < r; ++i) {
            if (i == k) continue;
            for (int j = k + 1; j < r; ++j) {
                __int128 quot = 0;
                if (apply_quot(pivot, aug[i][j], aug[i][k], aug[k][j], prev, quot) == DIV_OVERFLOW)
                    return PREP_OVERFLOW;
                aug[i][j] = quot;
                note_i128(quot);
            }
            for (int j = r; j <= r + k; ++j) {
                __int128 quot = 0;
                if (apply_quot(pivot, aug[i][j], aug[i][k], aug[k][j], prev, quot) == DIV_OVERFLOW)
                    return PREP_OVERFLOW;
                aug[i][j] = quot;
                note_i128(quot);
            }
            if (i > k) aug[i][r + i] = pivot;
        }
        prev = pivot;
    }
    if (prev != pp.D128) {
        std::fprintf(stderr, "adjugate det mismatch with Bareiss D\n");
        std::abort();
    }
    int maxb = bitlen_i128(pp.D128);
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j < r; ++j) {
            pp.adj128[i][j] = aug[i][r + j];
            int b = bitlen_i128(pp.adj128[i][j]);
            if (b > maxb) maxb = b;
        }
    }
    for (int fi = 0; fi < pp.nF; ++fi) {
        int f = pp.F[fi];
        __int128 kf = pp.D128;
        __int128 g = pp.D128;
        for (int a = 0; a < r; ++a) {
            __int128 acc = 0;
            for (int b = 0; b < r; ++b) {
                int64_t mbf = M[pp.P[b] * n + f];
                if (mbf == 0) continue;
                __int128 term;
                if (__builtin_mul_overflow(pp.adj128[a][b], (__int128)mbf, &term)) return PREP_OVERFLOW;
                if (__builtin_add_overflow(acc, term, &acc)) return PREP_OVERFLOW;
            }
            __int128 kp;
            if (__builtin_sub_overflow((__int128)0, acc, &kp)) return PREP_OVERFLOW;
            if (i128_is_min(kp)) return PREP_OVERFLOW;
            pp.ker_P128[fi][a] = kp;
            if (kp != 0) g = igcd128(g, kp);
        }
        if (g <= 0) {
            std::fprintf(stderr, "kernel gcd non-positive\n");
            std::abort();
        }
        if (g > 1) {
            auto div_exact = [](__int128 num, __int128 den, __int128& q) -> bool {
                q = num / den;
                return (__int128)((unsigned __int128)q * (unsigned __int128)den) == num;
            };
            __int128 qf;
            if (!div_exact(kf, g, qf)) {
                std::fprintf(stderr, "kernel gcd div failed on f\n");
                std::abort();
            }
            kf = qf;
            for (int a = 0; a < r; ++a) {
                __int128 qa;
                if (!div_exact(pp.ker_P128[fi][a], g, qa)) {
                    std::fprintf(stderr, "kernel gcd div failed on P\n");
                    std::abort();
                }
                pp.ker_P128[fi][a] = qa;
            }
        }
        pp.ker_f128[fi] = kf;
        note_i128(kf);
        int b = bitlen_i128(kf);
        if (b > maxb) maxb = b;
        for (int a = 0; a < r; ++a) {
            int bb = bitlen_i128(pp.ker_P128[fi][a]);
            if (bb > maxb) maxb = bb;
        }
    }
    pp.child_bits = maxb;
    pp.use_i128 = true;
    pp.parent_ok = true;
    return PREP_OK;
}

// 1 accept, 0 reject, -1 the narrow accumulator overflowed (caller uses i256).
static int check_border_narrow(const ParentProj& pp, const int64_t* c, int64_t delta) {
    const int r = pp.rP;
    int64_t cP[ParentProj::MAXR];
    for (int a = 0; a < r; ++a) cP[a] = c[pp.P[a]];
    for (int fi = 0; fi < pp.nF; ++fi) {
        __int128 acc;
        if (__builtin_mul_overflow(pp.ker_f128[fi], (__int128)c[pp.F[fi]], &acc)) return -1;
        for (int a = 0; a < r; ++a) {
            if (cP[a] == 0) continue;
            __int128 t;
            if (__builtin_mul_overflow(pp.ker_P128[fi][a], (__int128)cP[a], &t)) return -1;
            if (__builtin_add_overflow(acc, t, &acc)) return -1;
        }
        if (acc != 0) {
            ++gstat.killed_ker;
            return 0;
        }
    }
    __int128 quad = 0;
    for (int i = 0; i < r; ++i) {
        __int128 ci = cP[i];
        if (ci == 0) continue;
        __int128 ci2, term;
        if (__builtin_mul_overflow(ci, ci, &ci2)) return -1;
        if (__builtin_mul_overflow(pp.adj128[i][i], ci2, &term)) return -1;
        if (__builtin_add_overflow(quad, term, &quad)) return -1;
        __int128 row = 0;
        for (int j = i + 1; j < r; ++j) {
            __int128 cj = cP[j];
            if (cj == 0) continue;
            __int128 t;
            if (__builtin_mul_overflow(pp.adj128[i][j], cj, &t)) return -1;
            if (__builtin_add_overflow(row, t, &row)) return -1;
        }
        if (row != 0) {
            __int128 two, term2;
            if (__builtin_mul_overflow(row, ci, &term2)) return -1;
            if (__builtin_mul_overflow(term2, (__int128)2, &two)) return -1;
            if (__builtin_add_overflow(quad, two, &quad)) return -1;
        }
    }
    __int128 scaled, dx;
    if (__builtin_mul_overflow(pp.D128, (__int128)delta, &scaled)) return -1;
    if (__builtin_sub_overflow(scaled, quad, &dx)) return -1;
    note_i128(dx);
    if (dx < 0) return 0;
    if (dx == 0) return 1;
    return (pp.rP + 1) <= pp.rmax ? 1 : 0;
}

static int check_border_wide(const ParentProj& pp, const int64_t* c, int64_t delta) {
    const int r = pp.rP;
    int64_t cP[ParentProj::MAXR];
    for (int a = 0; a < r; ++a) cP[a] = c[pp.P[a]];
    for (int fi = 0; fi < pp.nF; ++fi) {
        I256 acc = i256_mul_i64(i256_from_i128(pp.ker_f128[fi]), c[pp.F[fi]]);
        for (int a = 0; a < r; ++a) {
            if (cP[a] == 0) continue;
            acc = i256_add(acc, i256_mul_i64(i256_from_i128(pp.ker_P128[fi][a]), cP[a]));
        }
        if (!i256_is_zero(acc)) {
            ++gstat.killed_ker;
            return 0;
        }
    }
    I256 quad{};
    for (int i = 0; i < r; ++i) {
        int64_t ci = cP[i];
        if (ci == 0) continue;
        __int128 ci2 = (__int128)ci * (__int128)ci;
        quad = i256_add(quad, i256_mul_i128(pp.adj128[i][i], ci2));
        I256 row{};
        for (int j = i + 1; j < r; ++j) {
            if (cP[j] == 0) continue;
            row = i256_add(row, i256_mul_i64(i256_from_i128(pp.adj128[i][j]), cP[j]));
        }
        if (!i256_is_zero(row)) {
            I256 term = i256_mul_i64(row, ci);
            quad = i256_add(quad, i256_add(term, term));
        }
    }
    I256 dx = i256_sub(i256_mul_i64(i256_from_i128(pp.D128), delta), quad);
    note_i256(dx);
    int sgn = i256_sgn(dx);
    if (sgn < 0) return 0;
    if (sgn == 0) return 1;
    return (pp.rP + 1) <= pp.rmax ? 1 : 0;
}

static int check_border_i128_impl(ParentProj& pp, const int64_t* c, int64_t delta) {
    if (!pp.parent_ok) return 0;
    if (pp.rP == 0) {
        for (int i = 0; i < pp.n; ++i) {
            if (c[i] != 0) {
                ++gstat.killed_ker;
                return 0;
            }
        }
        if (delta < 0) return 0;
        if (delta == 0) return 1;
        return 1 <= pp.rmax ? 1 : 0;
    }
    bool narrow = pp.child_bits <= 96;
    if (narrow) {
        for (int i = 0; i < pp.n; ++i) {
            if (c[i] > 64 || c[i] < -64) {
                narrow = false;
                break;
            }
        }
    }
    if (narrow) {
        int rc = check_border_narrow(pp, c, delta);
        if (rc >= 0) return rc;
    }
    return check_border_wide(pp, c, delta);
}

static void mpz_set_i128(mpz_t z, __int128 x) {
    bool neg = x < 0;
    unsigned __int128 u;
    if (i128_is_min(x)) {
        u = (unsigned __int128)1 << 127;
        neg = true;
    } else if (neg) {
        u = (unsigned __int128)(-x);
    } else {
        u = (unsigned __int128)x;
    }
    uint64_t limbs[2] = {(uint64_t)u, (uint64_t)(u >> 64)};
    int nlim = limbs[1] ? 2 : (limbs[0] ? 1 : 0);
    if (nlim == 0) {
        mpz_set_ui(z, 0);
        return;
    }
    mpz_import(z, nlim, -1, sizeof(uint64_t), 0, 0, limbs);
    if (neg) mpz_neg(z, z);
}

static bool borders_match(ParentProj& a, ParentProj& b, const int64_t* c, int64_t delta, const char* tag) {
    bool ba = a.check_border(c, delta);
    bool bb = b.check_border(c, delta);
    if (ba != bb) {
        std::fprintf(stderr, "border mismatch %s\n", tag);
        return false;
    }
    return true;
}

static bool proj_match(const int64_t* M, int n, int rmax, ParentProj& fast, ParentProj& slow, bool require_i128) {
    g_arith_mode = 0;
    fast.prepare_matrix(M, n, rmax);
    bool used = fast.use_i128;
    bool okf = fast.parent_ok;
    g_arith_mode = 1;
    slow.prepare_matrix(M, n, rmax);
    g_arith_mode = 0;
    if (okf != slow.parent_ok) {
        std::fprintf(stderr, "parent_ok mismatch n=%d rmax=%d fast %d slow %d\n", n, rmax, (int)okf,
                     (int)slow.parent_ok);
        return false;
    }
    if (!okf) return true;
    if (require_i128 && !used) {
        std::fprintf(stderr, "expected i128 path n=%d rmax=%d\n", n, rmax);
        return false;
    }
    if (fast.rP != slow.rP || fast.nF != slow.nF) return false;
    for (int i = 0; i < fast.rP; ++i)
        if (fast.P[i] != slow.P[i]) return false;
    for (int i = 0; i < fast.nF; ++i)
        if (fast.F[i] != slow.F[i]) return false;
    mpz_t tmp;
    mpz_init(tmp);
    bool ok = true;
    if (used) {
        mpz_set_i128(tmp, fast.D128);
        if (mpz_cmp(tmp, slow.D) != 0) ok = false;
        for (int i = 0; i < fast.rP && ok; ++i)
            for (int j = 0; j < fast.rP; ++j) {
                mpz_set_i128(tmp, fast.adj128[i][j]);
                if (mpz_cmp(tmp, slow.adj[i][j]) != 0) ok = false;
            }
        for (int fi = 0; fi < fast.nF && ok; ++fi) {
            mpz_set_i128(tmp, fast.ker_f128[fi]);
            if (mpz_cmp(tmp, slow.ker_f[fi]) != 0) ok = false;
            for (int a = 0; a < fast.rP; ++a) {
                mpz_set_i128(tmp, fast.ker_P128[fi][a]);
                if (mpz_cmp(tmp, slow.ker_P[fi][a]) != 0) ok = false;
            }
        }
    } else if (mpz_cmp(fast.D, slow.D) != 0) {
        ok = false;
    }
    mpz_clear(tmp);
    if (!ok) {
        std::fprintf(stderr, "factor mismatch n=%d used %d\n", n, (int)used);
        return false;
    }
    int64_t c[ParentProj::MAXN];
    for (int i = 0; i < n; ++i) c[i] = 0;
    if (!borders_match(fast, slow, c, 0, "zero")) return false;
    if (!borders_match(fast, slow, c, 1, "d1")) return false;
    if (!borders_match(fast, slow, c, -1, "neg")) return false;
    if (n > 0) {
        for (int i = 0; i < n; ++i) c[i] = M[i];
        if (!borders_match(fast, slow, c, M[0], "row0")) return false;
        c[0] += 1;
        if (!borders_match(fast, slow, c, M[0] + 5, "perturb")) return false;
    }
    return true;
}

static bool selftest_i128_div_roundtrip() {
    uint64_t rng = 0xA5A5A5A5ULL;
    for (int i = 0; i < 400; ++i) {
        rng = mix64(rng);
        unsigned __int128 ua = rng;
        rng = mix64(rng);
        ua |= (unsigned __int128)(rng & ((1ULL << 40) - 1)) << 64;
        rng = mix64(rng);
        unsigned __int128 ub = (rng % 1000003ULL) + 1ULL;
        rng = mix64(rng);
        if (rng & 1) ub |= (unsigned __int128)((rng % 1000ULL) + 1ULL) << 50;
        __int128 a = (__int128)ua;
        __int128 b = (__int128)ub;
        if (i128_is_min(a)) a = 3;
        if (i128_is_min(b)) b = 5;
        rng = mix64(rng);
        if (rng & 4) a = -a;
        if (rng & 8) b = -b;
        if (i128_is_min(a) || i128_is_min(b) || b == 0) continue;
        __int128 q = 0;
        DivKind st = i256_div_exact(i256_mul_i128(a, b), b, q);
        if (st != DIV_OK || q != a) {
            std::fprintf(stderr, "i128 div roundtrip %d\n", i);
            return false;
        }
    }
    return true;
}

static bool selftest_i128_proj() {
    if (!selftest_i128_div_roundtrip()) return false;
    ParentProj* fast = new ParentProj();
    ParentProj* slow = new ParentProj();
    const int64_t B[25] = {4, 1, 2, 5, 6, 1, 5, 1, 6, 1, 2, 1, 6, 3, -2, 5, 6, 3, 11, 7, 6, 1, -2, 7, 14};
    if (!proj_match(B, 5, 4, *fast, *slow, true)) {
        delete fast;
        delete slow;
        return false;
    }
    const int64_t indef[4] = {0, 1, 1, 0};
    if (!proj_match(indef, 2, 2, *fast, *slow, false)) {
        delete fast;
        delete slow;
        return false;
    }
    int64_t eye4[16] = {};
    for (int i = 0; i < 4; ++i) eye4[i * 4 + i] = 1;
    if (!proj_match(eye4, 4, 2, *fast, *slow, false)) {
        delete fast;
        delete slow;
        return false;
    }
    uint64_t rng = 0x1111ULL;
    for (int trial = 0; trial < 6; ++trial) {
        int A[8][8];
        for (int i = 0; i < 8; ++i)
            for (int j = 0; j < 8; ++j) {
                rng = mix64(rng);
                A[i][j] = (int)(rng % 7) - 3;
            }
        int64_t G[64];
        for (int i = 0; i < 8; ++i)
            for (int j = 0; j < 8; ++j) {
                int s = 0;
                for (int t = 0; t < 8; ++t) s += A[t][i] * A[t][j];
                G[i * 8 + j] = s;
            }
        if (!proj_match(G, 8, 8, *fast, *slow, true)) {
            delete fast;
            delete slow;
            return false;
        }
    }
    int64_t big[144] = {};
    for (int i = 0; i < 12; ++i) big[i * 12 + i] = 1000000;
    if (!proj_match(big, 12, 12, *fast, *slow, false)) {
        delete fast;
        delete slow;
        return false;
    }
    delete fast;
    delete slow;
    return true;
}

static bool selftest_parent_proj() {
    ParentProj pp;
    // 1. Test M_{PP} * adj == D * I_{rP} and M * k_f == 0 on a rank-3 5x5 PSD matrix.
    // Rows 3 = row 0 + row 1, row 4 = 2*row 0 - row 2.
    const int64_t B[25] = {
        4, 1, 2, 5, 6,
        1, 5, 1, 6, 1,
        2, 1, 6, 3, -2,
        5, 6, 3, 11, 7,
        6, 1, -2, 7, 14
    };
    pp.prepare_matrix(B, 5, 4);
    if (!pp.parent_ok || pp.rP != 3 || pp.nF != 2) return false;
    mpz_t sum, prod;
    mpz_init(sum);
    mpz_init(prod);
    // Verify M_{PP} * adj == D * I_3
    for (int i = 0; i < pp.rP; ++i) {
        for (int j = 0; j < pp.rP; ++j) {
            mpz_set_si(sum, 0);
            for (int k = 0; k < pp.rP; ++k) {
                mpz_mul_si(prod, pp.adj[k][j], (long)B[pp.P[i] * 5 + pp.P[k]]);
                mpz_add(sum, sum, prod);
            }
            if (i == j) {
                if (mpz_cmp(sum, pp.D) != 0) {
                    mpz_clear(sum);
                    mpz_clear(prod);
                    return false;
                }
            } else {
                if (mpz_sgn(sum) != 0) {
                    mpz_clear(sum);
                    mpz_clear(prod);
                    return false;
                }
            }
        }
    }
    // Verify M * k_f == 0 for every f in F.
    for (int fi = 0; fi < pp.nF; ++fi) {
        int f = pp.F[fi];
        for (int row = 0; row < 5; ++row) {
            mpz_mul_si(sum, pp.ker_f[fi], (long)B[row * 5 + f]);
            for (int a = 0; a < pp.rP; ++a) {
                mpz_mul_si(prod, pp.ker_P[fi][a], (long)B[row * 5 + pp.P[a]]);
                mpz_add(sum, sum, prod);
            }
            if (mpz_sgn(sum) != 0) {
                mpz_clear(sum);
                mpz_clear(prod);
                return false;
            }
        }
    }
    mpz_clear(sum);
    mpz_clear(prod);

    // Verify check_border matches standalone Bareiss on 5 test borders.
    auto check_agree = [&](const int64_t* M, int n, int rmax, const int64_t* c, int64_t delta) -> bool {
        pp.prepare_matrix(M, n, rmax);
        bool got_pp = pp.check_border(c, delta);
        int N = n + 1;
        vector<int64_t> ext((size_t)N * N);
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) ext[(size_t)i * N + j] = M[i * n + j];
            ext[(size_t)i * N + n] = c[i];
            ext[(size_t)n * N + i] = c[i];
        }
        ext[(size_t)n * N + n] = delta;
        int rk = 0;
        bool got_b = GB->psd_rank(ext.data(), N, rmax, &rk);
        return got_pp == got_b;
    };
    // Exact linear combination of rows: c = row 0 -> schur = 0, accept even at rmax = 3.
    const int64_t c_in_col[5] = {4, 1, 2, 5, 6};
    if (!check_agree(B, 5, 3, c_in_col, 4)) return false;
    if (!check_agree(B, 5, 3, c_in_col, 5)) return false;  // rank 4 > rmax 3 -> reject
    if (!check_agree(B, 5, 4, c_in_col, 5)) return false;  // rank 4 <= rmax 4 -> accept
    if (!check_agree(B, 5, 4, c_in_col, 3)) return false;  // negative schur -> reject
    // Not in col(B): perturb c[3].
    const int64_t c_not_col[5] = {4, 1, 2, 6, 6};
    if (!check_agree(B, 5, 4, c_not_col, 100)) return false;  // kernel reject

    // Test rP == 0 case (zero 3x3 matrix).
    const int64_t Z3[9] = {};
    const int64_t cz0[3] = {0, 0, 0};
    const int64_t cz1[3] = {0, 1, 0};
    if (!check_agree(Z3, 3, 0, cz0, 0)) return false;
    if (!check_agree(Z3, 3, 0, cz0, 1)) return false;
    if (!check_agree(Z3, 3, 1, cz0, 1)) return false;
    if (!check_agree(Z3, 3, 1, cz0, -1)) return false;
    if (!check_agree(Z3, 3, 1, cz1, 5)) return false;
    return true;
}

static bool selftest_rank2_and_group() {
    // Cross-check fast Rank2_49 against full ge_mod7 on rank 0, 1, 2, 3 symmetric matrices.
    const int mats[4][4][4] = {
        {{0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}},
        {{1, 2, 3, 0}, {2, 4, 6, 0}, {3, 6, 2, 0}, {0, 0, 0, 0}},
        {{1, 0, 2, 1}, {0, 2, 1, 3}, {2, 1, 5, 4}, {1, 3, 4, 2}},
        {{1, 0, 0, 0}, {0, 1, 0, 0}, {0, 0, 1, 0}, {0, 0, 0, 0}}
    };
    for (int mi = 0; mi < 4; ++mi) {
        int k = 4;
        F7Info f;
        f.nfree = k;
        int SFmat[kGE][kGE] = {};
        for (int i = 0; i < k; ++i)
            for (int j = 0; j < k; ++j) {
                f.SF[i][j] = mod7(mats[mi][i][j]);
                SFmat[i][j] = f.SF[i][j];
            }
        GE gs = ge_mod7(SFmat, k);
        f.r_SF = gs.rank;
        if (gs.rank == 1) {
            int p0 = gs.piv[0];
            f.spiv[0] = p0;
            int inv0 = kInv7[f.SF[p0][p0]];
            for (int i = 0; i < k; ++i) f.c1[i] = mod7(f.SF[i][p0] * inv0);
        } else if (gs.rank == 2) {
            int p0 = gs.piv[0], p1 = gs.piv[1];
            f.spiv[0] = p0;
            f.spiv[1] = p1;
            int a = f.SF[p0][p0], b = f.SF[p0][p1], d = f.SF[p1][p1];
            int idet = kInv7[mod7(a * d - b * b)];
            f.inv2[0][0] = mod7(d * idet);
            f.inv2[0][1] = mod7(-b * idet);
            f.inv2[1][0] = f.inv2[0][1];
            f.inv2[1][1] = mod7(a * idet);
            for (int i = 0; i < k; ++i) {
                f.a2[i] = mod7(f.SF[i][p0] * f.inv2[0][0] + f.SF[i][p1] * f.inv2[1][0]);
                f.b2[i] = mod7(f.SF[i][p0] * f.inv2[0][1] + f.SF[i][p1] * f.inv2[1][1]);
            }
        }
        uint64_t rng = 0x123456789ABCDEFULL ^ (uint64_t)mi;
        for (int tr = 0; tr < 40; ++tr) {
            int s_xf[4];
            for (int i = 0; i < 4; ++i) {
                rng = mix64(rng);
                s_xf[i] = (int)(rng % 7);
            }
            rng = mix64(rng);
            int s_xx = (int)(rng % 7);
            bool fast = rank2_49_fast_ok(f, s_xf, s_xx);
            int ext[kGE][kGE] = {};
            for (int i = 0; i < 4; ++i) {
                for (int j = 0; j < 4; ++j) ext[i][j] = f.SF[i][j];
                ext[i][4] = ext[4][i] = s_xf[i];
            }
            ext[4][4] = s_xx;
            bool exact = ge_mod7(ext, 5).rank <= 2;
            if (fast != exact) return false;
        }
    }

    // Verify signed action group preserves G and Mq, and tri/dyn_tri_after lengths.
    const auto& g7 = geom<7>();
    int pi[7] = {0, 3, 5, 1, 6, 2, 4};
    GroupElem ge = make_group_elem(g7, pi, 0b1010110);
    for (int i = 0; i < 42; ++i) {
        for (int j = 0; j < 42; ++j) {
            if (g7.Mq[ge.o[i]][ge.o[j]] != g7.Mq[i][j]) return false;
            if ((int)ge.eta[i] * (int)ge.eta[j] * g7.G[ge.o[i]][ge.o[j]] != g7.G[i][j]) return false;
        }
    }
    auto tri = tri_order(g7);
    if (tri.size() != 30 || tri[0] != 12 || tri[1] != 13 || tri[2] != 14 || tri[4] != 22) return false;
    auto dyn = dyn_tri_after(g7, 12);
    if (dyn.size() != 29) return false;
    for (size_t i = 0; i < 29; ++i)
        if (dyn[i] != tri[i + 1]) return false;
    auto dyn2 = dyn_tri_after(g7, 33);
    if (dyn2.size() != 29 || dyn2[0] != 32) return false;
    return true;
}

static bool selftest_r13_border() {
    // Exhaustively cross-check det_mod7_pp, invert_pp_det, and r13_border_fast vs r13_border_ref
    // across symmetric matrices of ranks 0, 9, 10, 11 (QR and QNR), 12 (QR and QNR), 13 (QR and QNR), 14.
    uint64_t rng = 0x517CC1B727220A95ULL;
    const int ranks[] = {0, 9, 10, 11, 11, 12, 12, 13, 13, 14};
    const int qr_want[] = {1, 1, 1, 1, 0, 1, 0, 1, 0, 1};
    for (int ci = 0; ci < 10; ++ci) {
        int r = ranks[ci];
        int n = (r + 3 <= 18) ? (r + 3) : 18;
        if (ci == 3) n = 11;  // also test nfree == 0 at rank 11
        for (int trial = 0; trial < 4; ++trial) {
            if (ci == 3 && trial >= 2) n = 15;  // also test nfree > 0 at rank 11 QR
            // Construct random symmetric matrix A = U^T D U mod 7 of exact rank r with desired QR(det).
            int U[16][20] = {};
            int D[16] = {};
            for (int i = 0; i < r; ++i) {
                U[i][i] = 1;
                for (int j = i + 1; j < n; ++j) {
                    rng = mix64(rng);
                    U[i][j] = (int)(rng % 7);
                }
                D[i] = 1;
            }
            if (r > 0 && qr_want[ci] == 0) D[0] = 3;  // 3 is QNR mod 7
            int A[kGE][kGE] = {};
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    int s = 0;
                    for (int k = 0; k < r; ++k) s += U[k][i] * D[k] * U[k][j];
                    A[i][j] = mod7(s);
                }
            }
            // Random symmetric permutation of indices so pivots are not just 0..r-1.
            int perm[20];
            for (int i = 0; i < n; ++i) perm[i] = i;
            for (int i = n - 1; i > 0; --i) {
                rng = mix64(rng);
                std::swap(perm[i], perm[rng % (uint64_t)(i + 1)]);
            }
            F7Info f{};
            f.n = n;
            f.coeff = -4;
            f.coeff_mod = 3;
            for (int i = 0; i < n; ++i) {
                f.is_piv[i] = 0;
                for (int j = 0; j < n; ++j) f.A[i][j] = A[perm[i]][perm[j]];
            }
            GE ge = ge_mod7(f.A, n);
            if (ge.rank != r) return false;
            f.rank = ge.rank;
            f.nfree = 0;
            for (int a = 0; a < r; ++a) {
                f.piv[a] = ge.piv[a];
                f.is_piv[ge.piv[a]] = 1;
            }
            for (int i = 0; i < n; ++i)
                if (!f.is_piv[i]) f.free_idx[f.nfree++] = i;
            for (int fi = 0; fi < f.nfree; ++fi) {
                int fc = f.free_idx[fi];
                for (int j = 0; j < n; ++j) f.kerN[fi][j] = 0;
                f.kerN[fi][fc] = 1;
                for (int a = 0; a < r; ++a) {
                    int kv = (ge.R[a][fc] == 0) ? 0 : (7 - ge.R[a][fc]);
                    f.kerN[fi][f.piv[a]] = kv;
                    f.kerP[fi][a] = kv;
                }
            }
            if (r == 11) {
                f.det7 = det_mod7_pp(f.A, f.piv, 11);
                if (f.det7 != principal_det(f.A, f.piv, 11)) return false;
            } else if (r == 12 || r == 13) {
                f.inv_ok = invert_pp_det(f.A, f.piv, r, f.inv, &f.det7);
                if (!f.inv_ok) return false;
                if (f.det7 != principal_det(f.A, f.piv, r)) return false;
            }
            // Test 30 borders: half random (mostly outside col(A)), half inside col(A).
            for (int bt = 0; bt < 30; ++bt) {
                rng = mix64(rng);
                f.diag = (int)(rng % 7);
                Child<42> row{};
                if (bt < 15) {
                    for (int i = 0; i < n; ++i) {
                        rng = mix64(rng);
                        f.Cx[i] = (int)(rng % 7);
                        rng = mix64(rng);
                        row.s[i] = (int8_t)((int)(rng % 3) - 1);
                    }
                } else {
                    int comb[20];
                    for (int i = 0; i < n; ++i) {
                        rng = mix64(rng);
                        comb[i] = (int)(rng % 7);
                    }
                    for (int i = 0; i < n; ++i) {
                        int ci_val = 0;
                        for (int j = 0; j < n; ++j) ci_val += f.A[i][j] * comb[j];
                        ci_val = mod7(ci_val);
                        rng = mix64(rng);
                        int sv = (int)(rng % 3) - 1;
                        row.s[i] = (int8_t)sv;
                        f.Cx[i] = mod7(ci_val - f.coeff * sv);
                    }
                }
                if (r13_border_fast(f, row) != r13_border_ref(f, row)) return false;
            }
        }
    }
    return true;
}

static bool selftest() {
    const int64_t eye3[9] = {1, 0, 0, 0, 1, 0, 0, 0, 1};
    int rk = -1;
    if (!GB->psd_rank(eye3, 3, 3, &rk) || rk != 3) return false;
    const int64_t schur0[4] = {1, 1, 1, 1};
    if (!GB->psd_rank(schur0, 2, 2, &rk) || rk != 1) return false;
    if (GB->psd_rank(schur0, 2, 0, &rk)) return false;
    const int64_t indef[4] = {0, 1, 1, 0};
    if (GB->psd_rank(indef, 2, 5, &rk)) return false;
    const int64_t neg[4] = {1, 0, 0, -1};
    if (GB->psd_rank(neg, 2, 5, &rk)) return false;
    const int64_t gram[9] = {2, 1, 1, 1, 2, 1, 1, 1, 2};
    if (!GB->psd_rank(gram, 3, 3, &rk) || rk != 3) return false;
    int64_t eye15[225];
    std::memset(eye15, 0, sizeof eye15);
    for (int i = 0; i < 15; ++i) eye15[i * 15 + i] = 1;
    if (!GB->psd_rank(eye15, 15, 15, &rk) || rk != 15) return false;
    int64_t eye16[256];
    std::memset(eye16, 0, sizeof eye16);
    for (int i = 0; i < 16; ++i) eye16[i * 16 + i] = 1;
    if (GB->psd_rank(eye16, 16, 15, &rk)) return false;
    const int64_t notcol[9] = {1, 0, 0, 0, 0, 1, 0, 1, 0};
    if (GB->psd_rank(notcol, 3, 5, &rk)) return false;

    g_arith_mode = 1;
    bool parent_ok_st = selftest_parent_proj();
    g_arith_mode = 0;
    if (!parent_ok_st) return false;
    if (!selftest_i128_proj()) return false;
    if (!selftest_rank2_and_group()) return false;
    if (!selftest_r13_border()) return false;

    int A[kGE][kGE] = {};
    for (int i = 0; i < 12; ++i) A[i][i] = 1;
    if (!r13_accept(A, 14)) return false;
    for (int i = 0; i < 13; ++i) A[i][i] = 1;
    if (!r13_accept(A, 14)) return false;
    A[12][12] = 3;
    if (r13_accept(A, 14)) return false;
    int E[kGE][kGE] = {};
    for (int i = 0; i < 14; ++i) E[i][i] = 1;
    if (r13_accept(E, 14)) return false;
    int J[kGE][kGE] = {};
    for (int i = 0; i < 12; ++i) J[i][i] = 1;
    J[12][13] = J[13][12] = 1;
    if (r13_accept(J, 14)) return false;

    const auto& g7 = geom<7>();
    if (g7.C(g7.P[kProjSS], 0, 0) != 10) return false;
    if (g7.C(g7.P[kProjSQ], 0, 0) != 5 || g7.C(g7.P[kProjSQ], 0, 1) != -1) return false;
    if (g7.C(g7.P[kProjRQ], 0, 0) != 50 || g7.C(g7.P[kProjRQ], 0, 1) != -10) return false;
    if (g7.Mq[0][1] != 2 || g7.G[0][0] != 2) return false;
    const auto& g11 = geom<11>();
    if (g11.C(g11.P[kProjSS], 0, 0) != 18) return false;
    if (g11.C(g11.P[kProjSQ], 0, 0) != 54 || g11.C(g11.P[kProjSQ], 0, 1) != -6) return false;
    if (g11.C(g11.P[kProjRQ], 0, 0) != 27 || g11.C(g11.P[kProjRQ], 0, 1) != -3) return false;
    const auto& g2 = geom<2>();
    if (g2.P[kProjSS].rmax != 0 || g2.P[kProjRS].rmax != 0) return false;
    if (g2.ORB != 2 || g7.ORB != 42 || g11.ORB != 110) return false;
    auto ord = note73_order(g7);
    if ((int)ord.size() != 30) return false;
    if (ord[0] != 12 || ord[1] != 13) return false;
    return true;
}

static int run_controls(const string& path) {
    auto toks = tokenize(path);
    std::printf("CONTROLS_FILE %s\n", path.c_str());
    size_t p = 0;
    int passed = 0, total = 0;
    auto need = [&](size_t k) {
        if (p + k > toks.size()) {
            std::fprintf(stderr, "truncated controls\n");
            std::exit(1);
        }
    };
    while (p < toks.size()) {
        if (toks[p] == "END") break;
        if (toks[p] == "CONTROLS") {
            p += 2;
            continue;
        }
        if (toks[p] != "CASE") {
            std::fprintf(stderr, "bad token %s\n", toks[p].c_str());
            std::exit(1);
        }
        need(4);
        string name = toks[p + 1];
        string kind = toks[p + 2];
        int expect = std::stoi(toks[p + 3]);
        p += 4;
        bool got = false;
        if (kind == "FRAME") {
            need(3);
            int m = std::stoi(toks[p]);
            string mode_s = toks[p + 1];
            int allow = std::stoi(toks[p + 2]);
            p += 3;
            need(1);
            int n = std::stoi(toks[p++]);
            need((size_t)n + 2ull * n * n);
            vector<int> idxs(n), Q(n * n), S(n * n);
            for (int i = 0; i < n; ++i) idxs[i] = std::stoi(toks[p++]);
            for (int i = 0; i < n * n; ++i) Q[i] = std::stoi(toks[p++]);
            for (int i = 0; i < n * n; ++i) S[i] = std::stoi(toks[p++]);
            SearchMode mode = MODE_I;
            if (mode_s == "II") mode = MODE_II;
            else if (mode_s == "III") mode = MODE_III;
            else if (mode_s == "D1") mode = MODE_D1;
            if (m == 2)
                got = frame_ok<2>(geom<2>(), idxs.data(), n, Q.data(), S.data(), mode, allow != 0);
            else if (m == 7)
                got = frame_ok<7>(geom<7>(), idxs.data(), n, Q.data(), S.data(), mode, allow != 0);
            else if (m == 11)
                got = frame_ok<11>(geom<11>(), idxs.data(), n, Q.data(), S.data(), mode, allow != 0);
            else {
                std::fprintf(stderr, "bad m %d\n", m);
                std::exit(1);
            }
        } else if (kind == "RAWPSD") {
            need(2);
            int rmax = std::stoi(toks[p++]);
            int n = std::stoi(toks[p++]);
            need((size_t)n * n);
            vector<int64_t> A((size_t)n * n);
            for (int i = 0; i < n * n; ++i) A[i] = std::stoll(toks[p++]);
            got = psd_cap(A.data(), n, rmax);
        } else if (kind == "RAWR13") {
            need(1);
            int n = std::stoi(toks[p++]);
            need((size_t)n * n);
            int A[kGE][kGE];
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j) A[i][j] = std::stoi(toks[p++]);
            got = r13_accept(A, n);
        } else if (kind == "RAWMOD49") {
            need(1);
            int n = std::stoi(toks[p++]);
            need((size_t)n * n);
            vector<int64_t> B((size_t)n * n);
            for (int i = 0; i < n * n; ++i) B[i] = std::stoll(toks[p++]);
            got = raw_mod7adic_accept(B.data(), n, false);
        } else if (kind == "RAWMOD343") {
            need(1);
            int n = std::stoi(toks[p++]);
            need((size_t)n * n);
            vector<int64_t> B((size_t)n * n);
            for (int i = 0; i < n * n; ++i) B[i] = std::stoll(toks[p++]);
            got = raw_mod7adic_accept(B.data(), n, true);
        } else if (kind == "RULE") {
            need(3);
            string rule = toks[p++];
            int m = std::stoi(toks[p++]);
            int n = std::stoi(toks[p++]);
            need((size_t)n + (size_t)n * n);
            vector<int> idxs(n);
            for (int i = 0; i < n; ++i) idxs[i] = std::stoi(toks[p++]);
            constexpr int ORB = Geom<7>::ORB;
            vector<int8_t> Q((size_t)ORB * ORB, 0);
            vector<int> Qd(n * n);
            for (int i = 0; i < n * n; ++i) Qd[i] = std::stoi(toks[p++]);
            for (int a = 0; a < n; ++a)
                for (int b = 0; b < n; ++b) Q[(size_t)idxs[a] * ORB + idxs[b]] = (int8_t)Qd[a * n + b];
            if (m != 7) {
                std::fprintf(stderr, "rule m %d\n", m);
                std::exit(1);
            }
            got = rule_allows<7>(geom<7>(), rule, idxs.data(), n, Q.data());
        } else {
            std::fprintf(stderr, "bad kind %s\n", kind.c_str());
            std::exit(1);
        }
        bool pass = got == (expect != 0);
        std::printf("CASE %s %s\n", name.c_str(), pass ? "PASS" : "FAIL");
        if (!pass) std::fprintf(stderr, "FAIL %s got %d expect %d\n", name.c_str(), (int)got, expect);
        ++total;
        if (pass) ++passed;
    }
    std::printf("CONTROLS_PASS %d %d\n", passed, total);
    std::printf("EXIT %d\n", passed == total ? 0 : 1);
    return passed == total ? 0 : 1;
}

// ---------------------------------------------------------------------------
// Round-4 cuts (merged from `scratch/r00_round4_20261205/bench_r4.cpp`):
//   1. `Corank0_Sq` (Lean-verified in Corank0SqBridge.lean): fast O(1) modular
//      QR pre-filter (mod 8 / mod 7 / mod 45 / mod 143) + exact integer Newton
//      sqrt on the prime-to-lambda part of every corank-0 principal minor of
//      M_sQ, M_sS, M_rS, M_rQ.
//   2. `Sylvester2_Mate` (Lean-verified in Corank0SqBridge.lean): exact border
//      determinant D*det = dx*dmx - beta^2 pruning of mate pairs (x, x^1),
//      all three r00 strata (kneser0 / single_arc / star) via
//      (q_xm, s_xm) in {(0,0),(1,+1),(1,-1)}, exact __int128 fast path with
//      GMP fallback, reused F7Info across the mate pair, mate-candidate carry
//      from depth d to d+1, lazy rS/rQ (t=2,3) Bareiss preparation.
//   3. New in v4: `--msS-exact-sq` (default OFF). At m=7, r13_of_quotientSystem
//      forces b_S odd and v2(disc L_sS) = 12 (even), so every nonzero 15x15
//      principal minor det(M_sS,P,P) = 2^18 * 7^(15-b_S) * u_P^2 is an EXACT
//      integer square (Note 82 section 4.1; paper argument, PENDING in Lean).
//      Applied at m==7 only (gate t == kProjSS && rmax == 15, which uniquely
//      identifies the m=7 M_sS; at m=2 sS has rmax 0, at m=11 rmax 44):
//        - direct corank-0 rank-15 M_sS border checks (check_child_proj_r4),
//        - inside Sylvester2_Mate when the mate pair completes M_sS rank 15,
//        - full-block rank-15 M_sS determinants in cd08_block_r4 (controls).
// ---------------------------------------------------------------------------

static bool g_use_corank0_sq = true;   // v4 default ON (bench_r4 defaulted OFF)
static int g_mate_sylv_mode = 2;      // v4 default 2 (full D1); bench_r4 defaulted 0 = off
static bool g_sylv_all_strata = true; // apply Sylvester2_Mate on star/single_arc too when hier.active
static bool g_carry_mate = true;      // pass surviving mate rows to depth+1
static bool g_lazy_rsrq = true;       // lazily prepare t=2,3 (rS, rQ) only after sQ+sS+Sylvester2_Mate
static bool g_inline_zker = false;    // optional exact Z kernel equations inside enumerate_rows_r4
static int64_t g_max_d2_visits = -1;
static int64_t g_d2_visits = 0;
static uint64_t g_killed_corank0_sq = 0;
static uint64_t g_killed_mate_sylv = 0;
static uint64_t g_skipped_rsrq_prep = 0;
static uint64_t g_carried_d3_nodes = 0;
static bool g_use_msS_exact_sq = false;  // --msS-exact-sq (default OFF): m=7 M_sS
                                         // exact perfect square, Note 82 section 4.1
static uint64_t g_killed_msS_exact_sq = 0;
static uint64_t g_progress_every = 0;    // --progress-every N: PROGRESS line every N nodes

// Precomputed exact quadratic-residue bitmasks (100% integer, 0 floats):
static constexpr uint64_t make_qr_mask(int mod) {
    uint64_t m = 0;
    for (int i = 0; i < mod; ++i) {
        int r = (i * i) % mod;
        m |= (1ULL << r);
    }
    return m;
}
static constexpr uint64_t kQR45 = make_qr_mask(45);
static constexpr uint32_t kQR11 = (uint32_t)make_qr_mask(11);
static constexpr uint32_t kQR13 = (uint32_t)make_qr_mask(13);
static constexpr uint32_t kQR7  = (uint32_t)make_qr_mask(7);

// Exact pure-integer Newton square root for unsigned __int128 (0 floats, converges in <= 8 steps).
static inline bool is_exact_sq_u128(unsigned __int128 u) {
    if (u <= 1u) return true;
    if (u <= (unsigned __int128)UINT64_MAX) {
        uint64_t v = (uint64_t)u;
        int bits = 64 - __builtin_clzll(v);
        uint64_t x = 1ULL << ((bits + 1) >> 1);
        while (true) {
            uint64_t y = (x + v / x) >> 1;
            if (y >= x) break;
            x = y;
        }
        return x * x == v;
    }
    uint64_t hi64 = (uint64_t)(u >> 64);
    int bits = 128 - __builtin_clzll(hi64);
    unsigned __int128 x = (unsigned __int128)1u << ((bits + 1) >> 1);
    while (true) {
        unsigned __int128 y = (x + u / x) >> 1;
        if (y >= x) break;
        x = y;
    }
    return x * x == u;
}

// Fast exact pure-integer square test after stripping prime factors of `lam`.
// Supported `lam` across m in {2, 7, 11}: primes subset of {2, 3, 5, 7}.
static inline bool is_prime_to_lam_sq_u128_fast(unsigned __int128 u, int lam) {
    if (u == 0u) return true;
    if (lam == 14 || lam == 28) {
        uint64_t lo = (uint64_t)u;
        if (lo != 0) {
            u >>= __builtin_ctzll(lo);
        } else {
            uint64_t hi = (uint64_t)(u >> 64);
            u = (unsigned __int128)(hi >> __builtin_ctzll(hi));
        }
        unsigned r7 = (unsigned)(u % 7u);
        while (r7 == 0u) {
            u /= 7u;
            r7 = (unsigned)(u % 7u);
        }
        if ((u & 7u) != 1u) return false;
        if (!((kQR7 >> r7) & 1u)) return false;
        if (!((kQR45 >> (unsigned)(u % 45u)) & 1ULL)) return false;
        unsigned r143 = (unsigned)(u % 143u);
        if (!((kQR11 >> (r143 % 11u)) & 1u)) return false;
        if (!((kQR13 >> (r143 % 13u)) & 1u)) return false;
        return is_exact_sq_u128(u);
    }

    if ((lam & 1) == 0) {
        uint64_t lo = (uint64_t)u;
        if (lo != 0) {
            u >>= __builtin_ctzll(lo);
        } else {
            uint64_t hi = (uint64_t)(u >> 64);
            u = (unsigned __int128)(hi >> __builtin_ctzll(hi));
        }
    }
    if (lam % 3 == 0) { while (u % 3u == 0u) u /= 3u; }
    if (lam % 5 == 0) { while (u % 5u == 0u) u /= 5u; }
    if (lam % 7 == 0) { while (u % 7u == 0u) u /= 7u; }

    unsigned r8 = (unsigned)(u & 7u);
    if (r8 == 2u || r8 == 3u || r8 == 5u || r8 == 6u || r8 == 7u) return false;
    if (!((kQR45 >> (unsigned)(u % 45u)) & 1ULL)) return false;
    unsigned r143 = (unsigned)(u % 143u);
    if (!((kQR11 >> (r143 % 11u)) & 1u)) return false;
    if (!((kQR13 >> (r143 % 13u)) & 1u)) return false;
    return is_exact_sq_u128(u);
}

// Pre-allocated GMP scratch buffers (zero per-call mpz_init / mpz_clear).
struct SylScratch {
    mpz_t tmp, z_dx, z_dmx, z_beta, z_num, z_q, z_r, z_D;
    SylScratch() {
        mpz_init2(tmp, 512);
        mpz_init2(z_dx, 256);
        mpz_init2(z_dmx, 256);
        mpz_init2(z_beta, 256);
        mpz_init2(z_num, 512);
        mpz_init2(z_q, 512);
        mpz_init2(z_r, 256);
        mpz_init2(z_D, 256);
    }
    ~SylScratch() {
        mpz_clear(tmp); mpz_clear(z_dx); mpz_clear(z_dmx); mpz_clear(z_beta);
        mpz_clear(z_num); mpz_clear(z_q); mpz_clear(z_r); mpz_clear(z_D);
    }
    void set_i128(mpz_t z, __int128 v) {
        bool neg = v < 0;
        unsigned __int128 u = neg ? (~(unsigned __int128)v + 1u) : (unsigned __int128)v;
        uint64_t hi = (uint64_t)(u >> 64);
        uint64_t lo = (uint64_t)u;
        if (hi == 0) {
            mpz_set_ui(z, (unsigned long)lo);
        } else {
            mpz_set_ui(z, (unsigned long)hi);
            mpz_mul_2exp(z, z, 64);
            mpz_add_ui(z, z, (unsigned long)lo);
        }
        if (neg) mpz_neg(z, z);
    }
    bool is_prime_to_lam_sq_mpz(const mpz_t z, int lam) {
        int sgn = mpz_sgn(z);
        if (sgn < 0) return false;
        if (sgn == 0) return true;
        mpz_set(tmp, z);
        if ((lam & 1) == 0) {
            mp_bitcnt_t tz = mpz_scan1(tmp, 0);
            if (tz > 0) mpz_tdiv_q_2exp(tmp, tmp, tz);
        }
        if (lam % 7 == 0) {
            while (mpz_divisible_ui_p(tmp, 7u)) mpz_divexact_ui(tmp, tmp, 7u);
        }
        if (lam % 3 == 0) {
            while (mpz_divisible_ui_p(tmp, 3u)) mpz_divexact_ui(tmp, tmp, 3u);
        }
        if (lam % 5 == 0) {
            while (mpz_divisible_ui_p(tmp, 5u)) mpz_divexact_ui(tmp, tmp, 5u);
        }
        if ((lam & 1) == 0) {
            if ((mpz_get_ui(tmp) & 7u) != 1u) return false;
        }
        if (!((kQR45 >> mpz_fdiv_ui(tmp, 45u)) & 1ULL)) return false;
        return mpz_perfect_square_p(tmp) != 0;
    }
};

static SylScratch* GSYL = nullptr;

// ---------------------------------------------------------------------------
// v5: exact W15 Hasse-Minkowski pruning (m=7 M_sS only; ZERO floating-point).
//
// For a positive-definite symmetric principal submatrix B of M_sS with strictly
// positive Bareiss leading principal minors D_0 = 1, D_1, ..., D_r taken
// along the pivot (placement) order, B is rationally congruent to
//     <D_0 D_1, D_1 D_2, ..., D_{r-1} D_r>,
// so for every prime p the Hasse invariant of B is the telescoping product
//     c_p(B) = prod_{k=1}^{r-1} (D_k, -D_{k+1})_p
// (and c_inf(B) = +1 since all D_k > 0). The engine computes the new minor of
// a child exactly as the border determinant dx = D*delta - c_P^T adj c_P =
// det(M|_{P union {x}}), so a rank raise rP -> rP+1 appends exactly one minor.
//
// Target rational class W15 (dim 15, det = 1 mod squares, c_2 = c_7 = -1,
// c_p = +1 for every other prime), per the PROVED (classical)
// ConwayLattice.MsSHasseW15Bridge (pivot15_hasW15Data, pivot14_hasW15Data) and
// the qf.py embed_ok reference semantics:
//   rank 15 (corank 0): D_15 is a perfect square AND c_2(B) = c_7(B) = -1 AND
//     (full mode) c_p(B) = +1 for every odd prime p != 7 dividing D_15.
//   rank 14 (corank 1): for every p in {2, 7} (full mode: plus every odd prime
//     p != 7 dividing D_14): c_p(B_14) * (D_14, -1)_p = c_p(W15).
//   rank 13 (corank 2): for every p in {2, 7} (full mode: plus every odd prime
//     p != 7 dividing D_13): if -sqfree(D_13) is a square in Q_p, then
//     c_p(W15) * c_p(B_13) * (D_13, -1)_p must be +1.
//   rank <= 12 (codim >= 3): no condition (qf.py embed_ok returns True).
// Only p in {2, 7} is checked in p27 mode (sound subset: fewer checks can only
// weaken the necessary condition, never unsoundly kill).
//
// SOUNDNESS RULE (non-negotiable): a state is never rejected at an odd prime
// unless that prime is PROVEN prime. For p < 2^64 the 7-base deterministic
// Miller-Rabin {2, 325, 9375, 28178, 450775, 9780504, 1795265022} is exact;
// any cofactor that cannot be split/certified within the fixed deterministic
// budget is SKIPPED and counted in g_unfactored_large_cofactors (skipping can
// only weaken the necessary condition, never unsoundly kill). Rejections at
// p = 2 and p = 7 need no primality certificate (fixed primes), and the
// rank-15 exact-square rejection is a pure integer perfect-square test.
//
// The M_sQ analogue is deliberately NOT implemented (PENDING in Lean; the v5
// gates fire only at t == kProjSS with p.rmax == 15, which uniquely identifies
// the m=7 M_sS projector: m=2 sS has rmax 0, m=11 sS has rmax 44).
// ---------------------------------------------------------------------------

static bool g_hasse_p27 = false;    // --hasse-w15-p27 (default OFF)
static bool g_hasse_full = false;   // --hasse-w15-full (default OFF)
static bool g_w15_corank2 = true;   // --no-w15-corank2 disables the rank-13 (corank 2) W15 rule
static unsigned long long g_w15_r13_kill_verdicts = 0;  // rank-13 KILL verdicts returned
static uint64_t g_killed_hasse_p2 = 0;
static uint64_t g_killed_hasse_p7 = 0;
static uint64_t g_killed_hasse_odd = 0;
static uint64_t g_killed_hasse_sq = 0;
static uint64_t g_unfactored_large_cofactors = 0;
static uint64_t g_hasse_parent_kills = 0;
static uint64_t g_hasse_child_kills = 0;
static uint64_t g_hasse_pair_kills = 0;
static uint64_t g_hasse_block_kills = 0;
static uint64_t g_hasse_checks = 0;   // verdicts evaluated (rank >= 13)

static inline bool hasse_w15_on() { return g_hasse_p27 || g_hasse_full; }

enum W15Code {
    W15_ACCEPT = 0,
    W15_KILL_P2 = 2,
    W15_KILL_P7 = 7,
    W15_KILL_ODD = 3,
    W15_KILL_SQ = 8
};

// ---- exact Hilbert symbols, __int128 fast path (zero floating-point) ----

// v_2 of a nonzero __int128 (sign irrelevant).
static inline int v2_i128(__int128 a) {
    unsigned __int128 u = (unsigned __int128)a;
    uint64_t lo = (uint64_t)u;
    if (lo != 0) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((uint64_t)(u >> 64));
}

// (a, b)_2 for nonzero integers a, b. The odd signed units are reduced mod 8
// with a two's-complement mask, which equals the mathematical residue.
static inline int hil2_i128(__int128 a, __int128 b) {
    int al = v2_i128(a);
    int be = v2_i128(b);
    __int128 u = a >> al;  // odd, signed
    __int128 v = b >> be;  // odd, signed
    int ru = (int)((uint64_t)u & 7);
    int rv = (int)((uint64_t)v & 7);
    int eu = ((ru - 1) >> 1) & 1;
    int ev = ((rv - 1) >> 1) & 1;
    int wu = ((ru * ru - 1) >> 3) & 1;
    int wv = ((rv * rv - 1) >> 3) & 1;
    int expo = (eu * ev + al * wv + be * wu) & 1;
    return expo ? -1 : 1;
}

// Legendre symbol of a 7-free unit residue u in 1..6.
static inline int legendre7_unit(int u) {
    if (u == 1 || u == 2 || u == 4) return 1;
    if (u == 3 || u == 5 || u == 6) return -1;
    std::fprintf(stderr, "legendre7_unit u=%d\n", u);
    std::abort();
}

// (a, b)_7 for nonzero integers a, b (exact; sign handled by the residues).
static int hil7_i128(__int128 a, __int128 b) {
    int al = 0;
    while (a % 7 == 0) {
        a /= 7;
        ++al;
    }
    int be = 0;
    while (b % 7 == 0) {
        b /= 7;
        ++be;
    }
    int r = 1;
    if ((al & 1) && (be & 1)) r = -1;  // eps(7) = (7-1)/2 = 3 odd
    if (be & 1) r *= legendre7_unit((int)(a % 7 < 0 ? a % 7 + 7 : a % 7));
    if (al & 1) r *= legendre7_unit((int)(b % 7 < 0 ? b % 7 + 7 : b % 7));
    return r;
}

// ---- exact Hilbert symbols, GMP mpz path (for the GMP ParentProj fallback
// and for odd primes in full mode; zero floating-point throughout) ----

// Pre-allocated scratch for every W15 evaluation (no per-call allocation).
struct W15Ctx {
    int r = 0;  // rank of the current case (number of minors)
    bool has128[16]{};
    bool hasz[16]{};
    __int128 c128[16]{};  // c128[k] = D_k, k = 1..r
    mpz_t cz[16];         // cz[k] = D_k as mpz

    mpz_t za, zb, zc, zt, zq, zr, zroot, zwork, zkey, zm1, zsq;
    mpz_t rx, ry, rt;
    mpz_t zst[24];  // factorization residual stack

    W15Ctx() {
        for (int k = 0; k < 16; ++k) mpz_init2(cz[k], 512);
        mpz_init2(za, 512);
        mpz_init2(zb, 512);
        mpz_init2(zc, 512);
        mpz_init2(zt, 512);
        mpz_init2(zq, 512);
        mpz_init2(zr, 512);
        mpz_init2(zroot, 512);
        mpz_init2(zwork, 512);
        mpz_init2(zkey, 512);
        mpz_init2(zm1, 512);
        mpz_init2(zsq, 512);
        mpz_init2(rx, 512);
        mpz_init2(ry, 512);
        mpz_init2(rt, 512);
        for (int i = 0; i < 24; ++i) mpz_init2(zst[i], 512);
        mpz_set_si(zm1, -1);
    }
    ~W15Ctx() {
        for (int k = 0; k < 16; ++k) mpz_clear(cz[k]);
        mpz_clear(za);
        mpz_clear(zb);
        mpz_clear(zc);
        mpz_clear(zt);
        mpz_clear(zq);
        mpz_clear(zr);
        mpz_clear(zroot);
        mpz_clear(zwork);
        mpz_clear(zkey);
        mpz_clear(zm1);
        mpz_clear(zsq);
        mpz_clear(rx);
        mpz_clear(ry);
        mpz_clear(rt);
        for (int i = 0; i < 24; ++i) mpz_clear(zst[i]);
    }

    void begin(int rr) {
        r = rr;
        for (int k = 0; k < 16; ++k) has128[k] = hasz[k] = false;
    }
    void set128(int k, __int128 v) {
        c128[k] = v;
        has128[k] = true;
    }
    void setz(int k, const mpz_t v) {
        mpz_set(cz[k], v);
        hasz[k] = true;
    }
    void ensure_dz() {
        for (int k = 1; k <= r; ++k) {
            if (!hasz[k]) {
                mpz_set_i128(cz[k], c128[k]);
                hasz[k] = true;
            }
        }
    }
    bool all128() const {
        for (int k = 1; k <= r; ++k)
            if (!has128[k]) return false;
        return true;
    }
};

static W15Ctx HW;

// (a, b)_2 for nonzero mpz a, b (b may be negative; exact).
static int hil2_mpz(const mpz_t a, const mpz_t b) {
    unsigned long al = (unsigned long)mpz_scan1(a, 0);
    unsigned long be = (unsigned long)mpz_scan1(b, 0);
    mpz_fdiv_q_2exp(HW.za, a, (mp_bitcnt_t)al);
    mpz_fdiv_q_2exp(HW.zb, b, (mp_bitcnt_t)be);
    // fdiv residue mod 8 of the signed odd unit == mathematical residue.
    int ru = (int)mpz_fdiv_ui(HW.za, 8u);
    int rv = (int)mpz_fdiv_ui(HW.zb, 8u);
    int eu = ((ru - 1) >> 1) & 1;
    int ev = ((rv - 1) >> 1) & 1;
    int wu = ((ru * ru - 1) >> 3) & 1;
    int wv = ((rv * rv - 1) >> 3) & 1;
    int expo = (eu * ev + (int)(al & 1) * wv + (int)(be & 1) * wu) & 1;
    return expo ? -1 : 1;
}

// (a, b)_7 for nonzero mpz a, b (exact).
static int hil7_mpz(const mpz_t a, const mpz_t b) {
    mpz_set(HW.za, a);
    mpz_set(HW.zb, b);
    int al = 0;
    while (mpz_divisible_ui_p(HW.za, 7u)) {
        mpz_divexact_ui(HW.za, HW.za, 7u);
        ++al;
    }
    int be = 0;
    while (mpz_divisible_ui_p(HW.zb, 7u)) {
        mpz_divexact_ui(HW.zb, HW.zb, 7u);
        ++be;
    }
    int r = 1;
    if ((al & 1) && (be & 1)) r = -1;
    if (be & 1) r *= legendre7_unit((int)mpz_fdiv_ui(HW.za, 7u));
    if (al & 1) r *= legendre7_unit((int)mpz_fdiv_ui(HW.zb, 7u));
    return r;
}

// ---- exact deterministic primality / factorization (full mode) ----

static inline uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static inline uint64_t mulmod_u64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((unsigned __int128)a * b % m);
}

static inline uint64_t powmod_u64(uint64_t b, uint64_t e, uint64_t m) {
    uint64_t r = 1 % m;
    while (e != 0) {
        if (e & 1) r = mulmod_u64(r, b, m);
        b = mulmod_u64(b, b, m);
        e >>= 1;
    }
    return r;
}

// Deterministic Miller-Rabin for n < 2^64 with the 7 bases
// {2, 325, 9375, 28178, 450775, 9780504, 1795265022}: EXACT for all n < 2^64
// (Feitsma/Sinclair database result). No floating-point anywhere.
static bool is_prime_u64(uint64_t n) {
    if (n < 2) return false;
    static const uint64_t kSmall[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; ++i) {
        if (n % kSmall[i] == 0) return n == kSmall[i];
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        ++s;
    }
    static const uint64_t kMRBases[7] = {2, 325, 9375, 28178, 450775, 9780504,
                                         1795265022ULL};
    for (int bi = 0; bi < 7; ++bi) {
        uint64_t a = kMRBases[bi] % n;
        if (a == 0) continue;
        uint64_t x = powmod_u64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int i = 1; i < s; ++i) {
            x = mulmod_u64(x, x, n);
            if (x == n - 1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

// Euler-criterion Legendre symbol of a unit residue u in 1..p-1, p odd prime
// (p < 2^64, so u^(p-1)/2 mod p is exact 64/128-bit integer arithmetic).
static int legendre_p_u64(uint64_t u, uint64_t p) {
    uint64_t t = powmod_u64(u, (p - 1) / 2, p);
    if (t == 1) return 1;
    if (t == p - 1) return -1;
    std::fprintf(stderr, "legendre_p_u64 u=%llu p=%llu t=%llu\n",
                 (unsigned long long)u, (unsigned long long)p,
                 (unsigned long long)t);
    std::abort();
}

// (a, b)_p for an odd prime p != 2, 7; a, b nonzero mpz (b may be negative).
static int hil_p_mpz(const mpz_t a, const mpz_t b, uint64_t p) {
    mpz_set(HW.za, a);
    mpz_set(HW.zb, b);
    int al = 0;
    while (mpz_divisible_ui_p(HW.za, (unsigned long)p)) {
        mpz_divexact_ui(HW.za, HW.za, (unsigned long)p);
        ++al;
    }
    int be = 0;
    while (mpz_divisible_ui_p(HW.zb, (unsigned long)p)) {
        mpz_divexact_ui(HW.zb, HW.zb, (unsigned long)p);
        ++be;
    }
    int r = 1;
    int eps = (int)(((p - 1) / 2) & 1);
    if (eps && (al & 1) && (be & 1)) r = -1;
    if (be & 1) {
        unsigned long u = mpz_fdiv_ui(HW.za, (unsigned long)p);
        r *= legendre_p_u64(u, p);
    }
    if (al & 1) {
        unsigned long v = mpz_fdiv_ui(HW.zb, (unsigned long)p);
        r *= legendre_p_u64(v, p);
    }
    return r;
}

// Deterministic-seed Pollard rho (Brent-free classic cycle) on 64-bit
// composite n; returns a nontrivial factor or 0 on budget exhaustion.
// The % n MUST happen inside the 128-bit product: casting the product to
// uint64_t first silently truncates it to its low 64 bits whenever the walk
// passes 2^32 (x*x >= 2^64), which derails the walk for n > 2^32 and makes
// rho fail on splittable composites (found 2026-12-05 on 24428011349461 =
// 4066861 * 6006601: every returned split is still a true divisor of n, so
// the bug could only cause SOUND skips - unfactored_large_cofactors - never
// an unsound kill). No 128-bit overflow: x < n < 2^64 so x*x + c < 2^128.
static uint64_t pollard_rho_u64(uint64_t n, uint64_t c, int budget) {
    uint64_t x = 2, y = 2, d = 1;
    for (int i = 0; i < budget; ++i) {
        x = (uint64_t)(((unsigned __int128)x * x + c) % n);
        y = (uint64_t)(((unsigned __int128)y * y + c) % n);
        y = (uint64_t)(((unsigned __int128)y * y + c) % n);
        uint64_t diff = x > y ? x - y : y - x;
        d = gcd_u64(diff, n);
        if (d != 1) break;
    }
    return (d != 1 && d != n) ? d : 0;
}

// Deterministic-seed Pollard rho over mpz (for cofactors >= 2^64); returns true
// with a nontrivial factor in d_out, false on budget exhaustion.
static bool pollard_rho_mpz(mpz_t d_out, const mpz_t n, uint64_t c, int budget) {
    mpz_set_ui(HW.rx, 2);
    mpz_set_ui(HW.ry, 2);
    mpz_set_ui(d_out, 1);
    for (int i = 0; i < budget; ++i) {
        mpz_mul(HW.rx, HW.rx, HW.rx);
        mpz_add_ui(HW.rx, HW.rx, (unsigned long)c);
        mpz_mod(HW.rx, HW.rx, n);
        mpz_mul(HW.ry, HW.ry, HW.ry);
        mpz_add_ui(HW.ry, HW.ry, (unsigned long)c);
        mpz_mod(HW.ry, HW.ry, n);
        mpz_mul(HW.ry, HW.ry, HW.ry);
        mpz_add_ui(HW.ry, HW.ry, (unsigned long)c);
        mpz_mod(HW.ry, HW.ry, n);
        mpz_sub(HW.rt, HW.rx, HW.ry);
        mpz_abs(HW.rt, HW.rt);
        mpz_gcd(d_out, HW.rt, n);
        if (mpz_cmp_ui(d_out, 1) != 0) break;
    }
    return mpz_cmp_ui(d_out, 1) > 0 && mpz_cmp(d_out, n) < 0;
}

// Distinct odd primes != 7 of a factorization (exponents irrelevant for the
// verdict prime sets). complete = false iff some cofactor or prime slot was
// skipped (sound: skipping only weakens the necessary condition). 20 slots:
// the product of the 20 smallest odd primes exceeds 2^88, so every value that
// fits in 128 bits has at most 19 distinct odd prime factors.
struct OddPrimeSet {
    uint64_t p[20];
    int n = 0;
    bool complete = true;
};

static void add_prime_u64(OddPrimeSet& out, uint64_t p) {
    if ((p & 1) == 0 || p == 7) return;  // caller strips 2 and 7 anyway
    for (int i = 0; i < out.n; ++i)
        if (out.p[i] == p) return;
    if (out.n < 20) {
        out.p[out.n++] = p;
    } else {
        out.complete = false;  // absurd for our magnitudes; skip soundly
    }
}

// Deterministic open-addressing memo for full-mode factorizations (pure
// integer; a std::unordered_map would pull in libc++'s float load-factor
// arithmetic in need_rehash and break the zero-FP contract). Pure value
// cache: does not affect any search decision, only speed. Values that do not
// fit in 128 bits are rare and simply not memoized.
struct FactMemoSlot {
    bool used = false;
    unsigned __int128 key = 0;
    OddPrimeSet val;
};
struct FactMemo {
    std::vector<FactMemoSlot> tab;
    size_t mask = 0;
    size_t count = 0;
    FactMemo() : tab(1024), mask(1023) {}
    static inline size_t hash_of(unsigned __int128 k) {
        uint64_t h = mix64((uint64_t)k);
        h = mix64(h ^ (uint64_t)(k >> 64));
        return (size_t)h;
    }
    const OddPrimeSet* find(unsigned __int128 k) const {
        for (size_t i = hash_of(k) & mask;; i = (i + 1) & mask) {
            const FactMemoSlot& s = tab[i];
            if (!s.used) return nullptr;
            if (s.key == k) return &s.val;
        }
    }
    void insert(unsigned __int128 k, const OddPrimeSet& v) {
        if (((count + 1) * 10) > ((mask + 1) * 7)) grow();
        for (size_t i = hash_of(k) & mask;; i = (i + 1) & mask) {
            FactMemoSlot& s = tab[i];
            if (!s.used) {
                s.used = true;
                s.key = k;
                s.val = v;
                ++count;
                return;
            }
            if (s.key == k) {
                s.val = v;
                return;
            }
        }
    }
    void grow() {
        const size_t nsz = (mask + 1) * 2;
        if (nsz > (1u << 17)) {
            // cap: reset instead of growing further (pure cache, sound)
            for (auto& s : tab) s.used = false;
            count = 0;
            return;
        }
        std::vector<FactMemoSlot> ntab(nsz);
        const size_t nmask = nsz - 1;
        for (const FactMemoSlot& s : tab) {
            if (!s.used) continue;
            for (size_t i = hash_of(s.key) & nmask;; i = (i + 1) & nmask) {
                if (!ntab[i].used) {
                    ntab[i] = s;
                    break;
                }
            }
        }
        tab.swap(ntab);
        mask = nmask;
    }
};
static FactMemo g_fact_memo;

// Distinct odd primes p != 7 dividing v > 0, exact deterministic
// factorization: strip 2 and 7, trial-divide by odd primes <= 997, then
// deterministic 7-base Miller-Rabin (< 2^64) + deterministic-seed bounded
// Pollard rho. Cofactors that resist the fixed budget are SKIPPED (sound;
// counted in g_unfactored_large_cofactors) and mark the set incomplete.
static void odd_primes_of_mpz(const mpz_t v_in, OddPrimeSet& out) {
    out.n = 0;
    out.complete = true;
    if (mpz_sgn(v_in) <= 0) return;
    bool small = mpz_sizeinbase(v_in, 2) <= 127;
    unsigned __int128 key = 0;
    if (small) {
        mpz_fdiv_q_2exp(HW.zkey, v_in, 64);
        key = (unsigned __int128)mpz_get_ui(v_in) |
              ((unsigned __int128)mpz_get_ui(HW.zkey) << 64);
        const OddPrimeSet* hit = g_fact_memo.find(key);
        if (hit) {
            out = *hit;
            return;
        }
    }
    mpz_set(HW.zwork, v_in);
    while (mpz_divisible_ui_p(HW.zwork, 2u)) mpz_divexact_ui(HW.zwork, HW.zwork, 2u);
    while (mpz_divisible_ui_p(HW.zwork, 7u)) mpz_divexact_ui(HW.zwork, HW.zwork, 7u);
    for (uint64_t p = 3; p <= 997; p += 2) {
        if (p == 7) continue;
        if (mpz_cmp_ui(HW.zwork, p * p) < 0) break;  // residual is 1 or prime
        while (mpz_divisible_ui_p(HW.zwork, (unsigned long)p)) {
            add_prime_u64(out, p);
            mpz_divexact_ui(HW.zwork, HW.zwork, (unsigned long)p);
        }
    }
    int nst = 0;
    if (mpz_cmp_ui(HW.zwork, 1) != 0 && nst < 24) mpz_set(HW.zst[nst++], HW.zwork);
    while (nst > 0) {
        mpz_set(HW.zwork, HW.zst[--nst]);
        if (mpz_cmp_ui(HW.zwork, 1) == 0) continue;
        if (mpz_sgn(HW.zwork) <= 0) {
            std::fprintf(stderr, "odd_primes: nonpositive residual\n");
            std::abort();
        }
        if (mpz_sizeinbase(HW.zwork, 2) <= 64) {
            uint64_t m = mpz_get_ui(HW.zwork);
            if (m == 1) continue;
            if (is_prime_u64(m)) {
                add_prime_u64(out, m);
                continue;
            }
            uint64_t d = 0;
            for (uint64_t c = 1; c <= 5 && d == 0; ++c) d = pollard_rho_u64(m, c, 70000);
            if (d == 0) {
                ++g_unfactored_large_cofactors;
                out.complete = false;
                continue;
            }
            if (nst + 2 > 24) {
                ++g_unfactored_large_cofactors;
                out.complete = false;
                continue;
            }
            mpz_set_ui(HW.zst[nst++], d);
            mpz_set_ui(HW.zst[nst++], m / d);
            continue;
        }
        bool split = false;
        for (uint64_t c = 1; c <= 5 && !split; ++c) {
            split = pollard_rho_mpz(HW.zq, HW.zwork, c, 70000);
        }
        if (!split) {
            ++g_unfactored_large_cofactors;
            out.complete = false;
            continue;
        }
        mpz_fdiv_qr(HW.zr, HW.zt, HW.zwork, HW.zq);
        if (mpz_sgn(HW.zt) != 0) {
            std::fprintf(stderr, "odd_primes: rho split inexact\n");
            std::abort();
        }
        if (nst + 2 > 24) {
            ++g_unfactored_large_cofactors;
            out.complete = false;
            continue;
        }
        mpz_set(HW.zst[nst++], HW.zq);
        mpz_set(HW.zst[nst++], HW.zr);
    }
    if (small) {
        g_fact_memo.insert(key, out);
    }
}

// ---- the verdict (current case in HW: minors D_1..D_r, r = HW.r) ----

// c_p(B) over the current case for p = 2.
static int w15_chain2() {
    if (HW.all128()) {
        int c = 1;
        for (int k = 1; k < HW.r; ++k) c *= hil2_i128(HW.c128[k], -HW.c128[k + 1]);
        return c;
    }
    HW.ensure_dz();
    int c = 1;
    for (int k = 1; k < HW.r; ++k) {
        mpz_neg(HW.zc, HW.cz[k + 1]);
        c *= hil2_mpz(HW.cz[k], HW.zc);
    }
    return c;
}

// c_p(B) over the current case for p = 7.
static int w15_chain7() {
    if (HW.all128()) {
        int c = 1;
        for (int k = 1; k < HW.r; ++k) {
            __int128 a = HW.c128[k];
            __int128 b = -HW.c128[k + 1];
            // odd p: two units give +1; only p | a*b terms can contribute.
            if (a % 7 == 0 || b % 7 == 0) c *= hil7_i128(a, b);
        }
        return c;
    }
    HW.ensure_dz();
    int c = 1;
    for (int k = 1; k < HW.r; ++k) {
        mpz_neg(HW.zc, HW.cz[k + 1]);
        c *= hil7_mpz(HW.cz[k], HW.zc);
    }
    return c;
}

// c_p(B) over the current case for an odd prime p != 7 (full mode; mpz path).
static int w15_chain_odd(uint64_t p) {
    HW.ensure_dz();
    int c = 1;
    for (int k = 1; k < HW.r; ++k) {
        if (!mpz_divisible_ui_p(HW.cz[k], (unsigned long)p) &&
            !mpz_divisible_ui_p(HW.cz[k + 1], (unsigned long)p))
            continue;  // units give +1 at odd p
        mpz_neg(HW.zc, HW.cz[k + 1]);
        c *= hil_p_mpz(HW.cz[k], HW.zc, p);
    }
    return c;
}

// (D_r, -1)_p for the current case (last minor vs -1).
static int w15_last_m1(uint64_t p) {
    if (p == 2) {
        if (HW.all128()) return hil2_i128(HW.c128[HW.r], -1);
        HW.ensure_dz();
        return hil2_mpz(HW.cz[HW.r], HW.zm1);
    }
    if (p == 7) {
        if (HW.all128()) return hil7_i128(HW.c128[HW.r], -1);
        HW.ensure_dz();
        return hil7_mpz(HW.cz[HW.r], HW.zm1);
    }
    HW.ensure_dz();
    return hil_p_mpz(HW.cz[HW.r], HW.zm1, (uint64_t)p);
}

// Is -sqfree(D_r) a square in Q_p? (v_p(D_r) even and the unit of -D_r is a
// local square at p; the unit is taken after stripping ALL p factors, which is
// the same square class as the unit of the squarefree part.)
static bool w15_negs_local_square(uint64_t p) {
    HW.ensure_dz();
    mpz_set(HW.zroot, HW.cz[HW.r]);
    long v = 0;
    while (mpz_divisible_ui_p(HW.zroot, (unsigned long)p)) {
        mpz_divexact_ui(HW.zroot, HW.zroot, (unsigned long)p);
        ++v;
    }
    if (v & 1) return false;
    if (p == 2) {
        // -unit == 1 mod 8  <=>  unit == 7 mod 8
        return mpz_fdiv_ui(HW.zroot, 8u) == 7u;
    }
    if (p == 7) {
        int u = (int)mpz_fdiv_ui(HW.zroot, 7u);
        // legendre(-unit, 7) == 1  <=>  unit in {3, 5, 6}
        return (u == 3 || u == 5 || u == 6);
    }
    unsigned long u = mpz_fdiv_ui(HW.zroot, (unsigned long)p);
    if (u == 0) {
        std::fprintf(stderr, "w15_negs_local_square: unit 0\n");
        std::abort();
    }
    return legendre_p_u64((uint64_t)p - (uint64_t)u, p) == 1;
}

// Distinct odd primes p != 7 dividing the last minor (full mode). At rank 15
// the last minor is a proven perfect square (checked first), so its exact
// integer root is factored instead (same prime set, half the size).
static void w15_odd_primes_last(OddPrimeSet& out) {
    HW.ensure_dz();
    if (mpz_sgn(HW.cz[HW.r]) <= 0) {
        out.n = 0;
        out.complete = true;
        return;
    }
    if (HW.r == 15) {
        mpz_sqrt(HW.zsq, HW.cz[HW.r]);
        odd_primes_of_mpz(HW.zsq, out);
    } else {
        odd_primes_of_mpz(HW.cz[HW.r], out);
    }
}

// Verdict for the current case; HW.r must be in {13, 14, 15}. Returns
// W15_ACCEPT or the kill code. Pure function of the minors and the mode.
static int w15_verdict() {
    const int r = HW.r;
    if (r < 13 || r > 15) return W15_ACCEPT;
    ++g_hasse_checks;
    // Defensive positivity guard (PSD Bareiss pivots are positive by
    // construction; anything else is accepted, never killed).
    for (int k = 1; k <= r; ++k) {
        if (HW.has128[k] && HW.c128[k] <= 0) return W15_ACCEPT;
    }
    HW.ensure_dz();
    for (int k = 1; k <= r; ++k) {
        if (mpz_sgn(HW.cz[k]) <= 0) return W15_ACCEPT;
    }
    if (r == 15) {
        // corank 0: exact square det AND full Hasse sign match.
        if (!mpz_perfect_square_p(HW.cz[15])) return W15_KILL_SQ;
        if (w15_chain2() != -1) return W15_KILL_P2;
        if (w15_chain7() != -1) return W15_KILL_P7;
        if (g_hasse_full) {
            OddPrimeSet ps;
            w15_odd_primes_last(ps);
            for (int i = 0; i < ps.n; ++i) {
                if (w15_chain_odd(ps.p[i]) != 1) return W15_KILL_ODD;
            }
        }
        return W15_ACCEPT;
    }
    if (r == 14) {
        // corank 1: c_p(B_14) * (D_14, -1)_p == c_p(W15) for the prime set.
        if (w15_chain2() * w15_last_m1(2) != -1) return W15_KILL_P2;
        if (w15_chain7() * w15_last_m1(7) != -1) return W15_KILL_P7;
        if (g_hasse_full) {
            OddPrimeSet ps;
            w15_odd_primes_last(ps);
            for (int i = 0; i < ps.n; ++i) {
                if (w15_chain_odd(ps.p[i]) * w15_last_m1(ps.p[i]) != 1)
                    return W15_KILL_ODD;
            }
        }
        return W15_ACCEPT;
    }
    // r == 13: corank 2: kill iff c_p(Wc) == -1 AND -sqfree(D_13) is a local
    // square at p, where c_p(Wc) = c_p(W15) * c_p(B_13) * (D_13, -1)_p.
    if (!g_w15_corank2) return W15_ACCEPT;
    if (w15_chain2() * w15_last_m1(2) == 1 && w15_negs_local_square(2))
        { ++g_w15_r13_kill_verdicts; return W15_KILL_P2; }
    if (w15_chain7() * w15_last_m1(7) == 1 && w15_negs_local_square(7))
        { ++g_w15_r13_kill_verdicts; return W15_KILL_P7; }
    if (g_hasse_full) {
        OddPrimeSet ps;
        w15_odd_primes_last(ps);
        for (int i = 0; i < ps.n; ++i) {
            if (w15_chain_odd(ps.p[i]) * w15_last_m1(ps.p[i]) == -1 &&
                w15_negs_local_square(ps.p[i]))
                { ++g_w15_r13_kill_verdicts; return W15_KILL_ODD; }
        }
    }
    return W15_ACCEPT;
}

static void w15_count_kill(int code) {
    switch (code) {
        case W15_KILL_P2: ++g_killed_hasse_p2; break;
        case W15_KILL_P7: ++g_killed_hasse_p7; break;
        case W15_KILL_ODD: ++g_killed_hasse_odd; break;
        case W15_KILL_SQ: ++g_killed_hasse_sq; break;
        default: break;
    }
}

// Load the parent's minors D_1..D_{pp.rP} into the case scratch.
static void w15_load_parent(const ParentProj& pp) {
    for (int k = 1; k <= pp.rP; ++k) {
        if (pp.use_i128) HW.set128(k, pp.minors128[k - 1]);
        else HW.setz(k, pp.minors[k - 1]);
    }
}

// Parent-level gate (checkpoint (a)): the parent's own rank-r pivot block,
// r = pp.rP in {13, 14, 15}, must embed in W15.
static bool w15_parent_ok(const ParentProj& pp, int* code_out) {
    if (!hasse_w15_on() || !pp.parent_ok) {
        *code_out = W15_ACCEPT;
        return true;
    }
    const int r = pp.rP;
    if (r < 13 || r > 15) {
        *code_out = W15_ACCEPT;
        return true;
    }
    HW.begin(r);
    w15_load_parent(pp);
    int code = w15_verdict();
    *code_out = code;
    return code == W15_ACCEPT;
}

// Child-level gate (checkpoint (b)): rank raise rP -> rP+1 with the new
// border minor dx > 0 (exact det(M|_{P union {x}})).
static bool w15_child_ok(const ParentProj& pp, const mpz_t dx_z, const __int128* dx128,
                        int* code_out) {
    const int rr = pp.rP + 1;
    HW.begin(rr);
    w15_load_parent(pp);
    if (dx128) HW.set128(rr, *dx128);
    else HW.setz(rr, dx_z);
    int code = w15_verdict();
    *code_out = code;
    return code == W15_ACCEPT;
}

// Mate-pair gate (checkpoint (c)): rank raise rP -> rP+2 with the nested
// minors (first border det, then the Sylvester determinant num/D). The class
// is invariant under which nested chain of nonzero minors is used.
static bool w15_pair_ok(const ParentProj& pp, const __int128* d1_128, const mpz_t d1_z,
                        const __int128* d2_128, const mpz_t d2_z, int* code_out) {
    const int rr = pp.rP + 2;
    HW.begin(rr);
    w15_load_parent(pp);
    if (d1_128) HW.set128(pp.rP + 1, *d1_128);
    else HW.setz(pp.rP + 1, d1_z);
    if (d2_128) HW.set128(rr, *d2_128);
    else HW.setz(rr, d2_z);
    int code = w15_verdict();
    *code_out = code;
    return code == W15_ACCEPT;
}

// Exact dx = D*delta - c_P^T adj c_P over mpz from the i128 parent data
// (mirrors the v4 fallback in check_child_proj_r4; writes GSYL->z_dx).
static void mpz_dx_from_i128_pp(const ParentProj& pp, const int64_t* c, int64_t delta) {
    const int r = pp.rP;
    mpz_set_si(GSYL->z_num, 0);
    for (int i = 0; i < r; ++i) {
        int64_t ci = c[pp.P[i]];
        if (ci == 0) continue;
        for (int j = 0; j < r; ++j) {
            int64_t cj = c[pp.P[j]];
            if (cj == 0) continue;
            GSYL->set_i128(GSYL->tmp, pp.adj128[i][j]);
            mpz_mul_si(GSYL->tmp, GSYL->tmp, (long)(ci * cj));
            mpz_add(GSYL->z_num, GSYL->z_num, GSYL->tmp);
        }
    }
    GSYL->set_i128(GSYL->z_D, pp.D128);
    mpz_mul_si(GSYL->z_dx, GSYL->z_D, (long)delta);
    mpz_sub(GSYL->z_dx, GSYL->z_dx, GSYL->z_num);
}

// Reuse parent F7Info for a different candidate orbit `x` on the SAME `st`:
static inline void rebind_f7_x(F7Info& f, const State<7>& st, int x) {
    const auto& g = *st.gm;
    const auto& ps = g.P[kProjSS];
    f.diag_raw = g.C(ps, x, x);
    f.diag = mod7(f.diag_raw);
    for (int i = 0; i < st.n; ++i) {
        int oa = st.placed[i];
        f.Cx_raw[i] = g.C(ps, x, oa);
        f.Cx[i] = mod7(f.Cx_raw[i]);
    }
}

// Fast exact `enumerate_rows_r4` with inlined `Z` kernel equations from `ParentProj` of `sQ`/`sS`
// using exact suffix `[min, max]` interval bounds in `__int128` (100% exact, 0 floats, overflow-guarded).
static void enumerate_rows_r4(const State<7>& st, int x, bool parity, bool use_l3, const F7Info* f7,
                              const HierInfo& hier, const ParentProj* ppQ, const ParentProj* ppS,
                              vector<Child<42>>& out) {
    using G = Geom<7>;
    constexpr int M = 7;
    constexpr int ORB = G::ORB;
    using Ch = Child<ORB>;
    const G& g = *st.gm;
    const int n = st.n;
    if (n == 0) { out.push_back(Ch{}); return; }

    struct Opt { int8_t q, s; };
    Opt doms[64][8];
    int ndom[64];
    bool line_complete[M] = {};
    for (int t = 0; t < 2; ++t) {
        int e = g.lines[x][t];
        line_complete[e] = (st.ecount[e] + 1 == g.PER);
    }

    for (int i = 0; i < n; ++i) {
        int w = st.placed[i];
        int ub = 2;
        bool same = (x / 2) == (w / 2);
        if (same || st.has2[w]) ub = 1;
        if (hier.active && x >= 12) {
            if (hier.tier >= 1 && g.Mq[x][w] == 1 && ub > 1) ub = 1;
            if (hier.tier >= 2 && w == (x ^ 1)) ub = 0;
        }
        ub = std::min(ub, g.ROWTOT - (int)st.rows[w]);
        int forced = 0;
        bool have_f = false, clash = false;
        for (int t = 0; t < 2; ++t) {
            int e = g.lines[x][t];
            int capw = 4 - 2 * g.E[e][w];
            int rem = capw - (int)st.esum[w][e];
            if (rem < ub) ub = rem;
            if (line_complete[e]) {
                if (!have_f) { forced = rem; have_f = true; }
                else if (forced != rem) clash = true;
            }
        }
        ndom[i] = 0;
        if (clash || ub < 0) continue;
        int qs[4], nq = 0;
        if (have_f) qs[nq++] = forced;
        else for (int q = 0; q <= ub; ++q) qs[nq++] = q;
        bool seenq[4] = {};
        for (int qi = 0; qi < nq; ++qi) {
            int q = qs[qi];
            if (q < 0 || q > ub || q > 2 || seenq[q]) continue;
            seenq[q] = true;
            if (q == 2 && (st.has2[w] || same)) continue;
            if (4 - g.Mq[x][w] - q < 0) continue;
            int svals[2], ns = 0;
            if (q != 1) svals[ns++] = 0;
            else { svals[ns++] = 1; svals[ns++] = -1; }
            for (int si = 0; si < ns; ++si) {
                int s = svals[si];
                bool ok = true;
                for (int t = 0; t < 2 && ok; ++t) {
                    int e = g.lines[x][t];
                    int nss = (int)st.ssum[w][e] + g.gv[e][x] * s;
                    if (line_complete[e]) {
                        if (nss != 0) ok = false;
                    } else if (use_l3) {
                        int need = (4 - 2 * g.E[e][w]) - (int)st.esum[w][e] - q;
                        if (iabs(nss) > need) ok = false;
                    }
                }
                if (!ok) continue;
                if (ndom[i] < 8) {
                    doms[i][ndom[i]].q = (int8_t)q;
                    doms[i][ndom[i]].s = (int8_t)s;
                    ++ndom[i];
                }
            }
        }
    }
    for (int i = 0; i < n; ++i)
        if (ndom[i] == 0) return;

    int gord[64];
    for (int i = 0; i < n; ++i) gord[i] = i;
    std::sort(gord, gord + n, [&](int a, int b) {
        if (ndom[a] != ndom[b]) return ndom[a] < ndom[b];
        return a < b;
    });

    // Build exact Z kernel equations from ParentProj of sQ (t=0) and sS (t=1):
    static constexpr int MAX_KEQ = 8;
    int n_keq = 0;
    bool keq_is_s[MAX_KEQ]{};
    __int128 keq_c[MAX_KEQ][64]{};
    __int128 keq_rhs[MAX_KEQ]{};
    __int128 keq_suf_min[MAX_KEQ][65]{};
    __int128 keq_suf_max[MAX_KEQ][65]{};

    auto add_proj_keqs = [&](const ParentProj* pp, int t) -> bool {
        if (!pp || !pp->parent_ok || !pp->use_i128 || pp->nF <= 0) return true;
        const auto& pr = g.P[t];
        const int d = -pr.coeff; // 2 for sQ, 4 for sS
        if (d <= 0) return true;
        const bool is_s = (pr.kind == 0);
        for (int fi = 0; fi < pp->nF && n_keq < MAX_KEQ; ++fi) {
            __int128 kv[64]{};
            bool safe = (bitlen_i128(pp->ker_f128[fi]) <= 105);
            kv[pp->F[fi]] = pp->ker_f128[fi];
            for (int a = 0; a < pp->rP && safe; ++a) {
                __int128 v = pp->ker_P128[fi][a];
                if (bitlen_i128(v) > 105) { safe = false; break; }
                kv[pp->P[a]] = v;
            }
            if (!safe) continue;
            __int128 num = 0;
            for (int j = 0; j < n; ++j) {
                if (kv[j] == 0) continue;
                int64_t cj = g.C(pr, x, st.placed[j]);
                num += kv[j] * (__int128)cj;
            }
            // Exact divisibility check: d MUST divide num!
            if ((num % (__int128)d) != 0) return false; // Immediate 0 rows!
            __int128 rhs = num / (__int128)d;

            int ke = n_keq;
            keq_is_s[ke] = is_s;
            keq_rhs[ke] = rhs;
            keq_suf_min[ke][n] = 0;
            keq_suf_max[ke][n] = 0;
            for (int pos = n - 1; pos >= 0; --pos) {
                int pi = gord[pos];
                __int128 c = kv[pi];
                keq_c[ke][pos] = c;
                __int128 lo = c * (__int128)(is_s ? doms[pi][0].s : doms[pi][0].q);
                __int128 hi = lo;
                for (int oi = 1; oi < ndom[pi]; ++oi) {
                    __int128 val = c * (__int128)(is_s ? doms[pi][oi].s : doms[pi][oi].q);
                    if (val < lo) lo = val;
                    if (val > hi) hi = val;
                }
                keq_suf_min[ke][pos] = keq_suf_min[ke][pos + 1] + lo;
                keq_suf_max[ke][pos] = keq_suf_max[ke][pos + 1] + hi;
            }
            if (rhs < keq_suf_min[ke][0] || rhs > keq_suf_max[ke][0]) return false; // Immediate 0 rows!
            ++n_keq;
        }
        return true;
    };

    if (g_inline_zker) {
        if (!add_proj_keqs(ppQ, 0)) return;
        if (!add_proj_keqs(ppS, 1)) return;
    }

    // Inline right-to-left F_7 RREF linear equations from ker_{F_7}(M_{sS}|_I) when rank >= 12.
    int eq_at_pos[64];
    for (int pos = 0; pos < n; ++pos) eq_at_pos[pos] = -1;
    int eq_len[64]{};
    int eq_var[64][64]{};
    int eq_coef[64][64]{};
    int eq_rhs[64]{};
    const bool use_f7_eqs =
        f7 && f7->nfree >= 1 &&
        ((f7->rank >= 12 && f7->rank <= 13) ||
         (g_use_r11_rref && f7->rank == 11 && f7->det7 != 0 && qr7(f7->det7)));
    if (use_f7_eqs) {
        int k = f7->nfree;
        int E[64][65];
        for (int e = 0; e < k; ++e) {
            int rhs_dot = 0;
            for (int j = 0; j < n; ++j) rhs_dot += f7->kerN[e][j] * f7->Cx[j];
            E[e][n] = mod7(2 * rhs_dot);
            for (int pos = 0; pos < n; ++pos) E[e][pos] = f7->kerN[e][gord[pos]];
        }
        int nrows = 0;
        for (int pos = n - 1; pos >= 0 && nrows < k; --pos) {
            int p = -1;
            for (int r = nrows; r < k; ++r) {
                if (E[r][pos] != 0) { p = r; break; }
            }
            if (p < 0) continue;
            if (p != nrows) for (int c = 0; c <= n; ++c) std::swap(E[nrows][c], E[p][c]);
            int invp = kInv7[E[nrows][pos]];
            for (int c = 0; c <= pos; ++c) E[nrows][c] = mod7(E[nrows][c] * invp);
            E[nrows][n] = mod7(E[nrows][n] * invp);
            for (int r = 0; r < k; ++r) {
                if (r == nrows || E[r][pos] == 0) continue;
                int fac = E[r][pos];
                for (int c = 0; c <= pos; ++c) E[r][c] = mod7(E[r][c] - fac * E[nrows][c]);
                E[r][n] = mod7(E[r][n] - fac * E[nrows][n]);
            }
            eq_at_pos[pos] = nrows;
            ++nrows;
        }
        for (int r = nrows; r < k; ++r) if (E[r][n] != 0) return;
        for (int pos = 0; pos < n; ++pos) {
            int eq = eq_at_pos[pos];
            if (eq < 0) continue;
            int len = 0;
            for (int j = 0; j < pos; ++j) {
                if (E[eq][j] != 0) {
                    eq_var[eq][len] = j;
                    eq_coef[eq][len] = E[eq][j];
                    ++len;
                }
            }
            eq_len[eq] = len;
            eq_rhs[eq] = E[eq][n];
        }
    }

    int capx[M], last_on[M];
    bool complete_x[M];
    for (int e = 0; e < M; ++e) {
        capx[e] = 4 - 2 * g.E[e][x];
        complete_x[e] = st.ecount[e] == g.PER - g.E[e][x];
        last_on[e] = -1;
    }
    for (int pos = 0; pos < n; ++pos) {
        int w = st.placed[gord[pos]];
        for (int t = 0; t < 2; ++t) last_on[g.lines[w][t]] = pos;
    }
    int close_e[64][8], close_n[64] = {};
    for (int e = 0; e < M; ++e) {
        if (!complete_x[e]) continue;
        if (last_on[e] < 0) { if (capx[e] != 0) return; }
        else { int p = last_on[e]; if (close_n[p] < 8) close_e[p][close_n[p]++] = e; }
    }

    struct Nbr { int j, q, s; };
    Nbr nbrs[64][64];
    int nnbr[64] = {};
    for (int i = 0; i < n; ++i) {
        int w = st.placed[i];
        for (int j = 0; j < n; ++j) {
            if (i == j) continue;
            int u = st.placed[j];
            int q = st.Q[w][u];
            if (!q) continue;
            nbrs[i][nnbr[i]++] = Nbr{j, q, (int)st.S[w][u]};
        }
    }

    struct Gen {
        const G* g;
        const State<7>* st;
        vector<Ch>* out;
        int x, n;
        bool parity, use_l3;
        int* gord;
        Opt (*doms)[8];
        int* ndom;
        int* capx;
        int (*close_e)[8];
        int* close_n;
        Nbr (*nbrs)[64];
        int* nnbr;
        int* eq_at_pos;
        int* eq_len;
        int (*eq_var)[64];
        int (*eq_coef)[64];
        int* eq_rhs;
        int n_keq;
        bool* keq_is_s;
        __int128 (*keq_c)[64];
        __int128* keq_rhs;
        __int128 (*keq_suf_min)[65];
        __int128 (*keq_suf_max)[65];
        __int128 keq_acc[MAX_KEQ]{};

        int esx[16]{}, ssx[16]{};
        int Bx[64]{}, Ax[64]{};
        int qv[64]{}, sv[64]{}, sv_pos[64]{};
        int nz_w[64]{}, nz_q[64]{}, nz_s[64]{};
        int n_nz = 0, tot = 0;
        bool two = false;

        void rec(int pos) {
            if (pos == n) {
                Ch c{};
                for (int i = 0; i < n; ++i) { c.q[i] = (int8_t)qv[i]; c.s[i] = (int8_t)sv[i]; }
                out->push_back(c);
                return;
            }
            int pi = gord[pos];
            int w = st->placed[pi];

            bool has_req_s = false;
            int req_s = 0;
            int eq = eq_at_pos[pos];
            if (eq >= 0) {
                int acc = 0, len = eq_len[eq];
                const int* ev = eq_var[eq];
                const int* ec = eq_coef[eq];
                for (int t = 0; t < len; ++t) acc += ec[t] * sv_pos[ev[t]];
                int need7 = mod7(eq_rhs[eq] - acc);
                if (need7 >= 2 && need7 <= 5) return;
                has_req_s = true;
                req_s = (need7 == 6) ? -1 : need7;
            }

            const int e0 = g->lines[w][0], e1 = g->lines[w][1];
            const int g0 = g->gv[e0][w], g1 = g->gv[e1][w];
            const int cap0 = capx[e0], cap1 = capx[e1];
            const int nn = nnbr[pi];
            const Nbr* nbs = nbrs[pi];
            const int16_t* dQw = st->dQ[w];
            const int16_t* rSw = st->rS[w];
            const int cn = close_n[pos];
            const int* ce = close_e[pos];

            auto viol = [&](int bx, int ax) {
                int ab = iabs(ax);
                if (bx < ab) return true;
                if (parity && ((bx - ab) & 1)) return true;
                return false;
            };

            int no = ndom[pi];
            for (int oi = 0; oi < no; ++oi) {
                int q = doms[pi][oi].q;
                int s = doms[pi][oi].s;
                if (has_req_s && s != req_s) continue;
                if (q == 2 && two) continue;
                if (tot + q > g->ROWTOT) continue;

                // Exact Z kernel equation interval pruning BEFORE touching Bx/Ax!
                if (n_keq > 0) {
                    bool kbad = false;
                    for (int ke = 0; ke < n_keq; ++ke) {
                        __int128 nacc = keq_acc[ke] + keq_c[ke][pos] * (__int128)(keq_is_s[ke] ? s : q);
                        if (nacc + keq_suf_max[ke][pos + 1] < keq_rhs[ke] ||
                            nacc + keq_suf_min[ke][pos + 1] > keq_rhs[ke]) {
                            kbad = true; break;
                        }
                    }
                    if (kbad) continue;
                }

                int nes0 = esx[e0] + q;
                if (nes0 > cap0) continue;
                int nes1 = esx[e1] + q;
                if (nes1 > cap1) continue;
                int nss0 = ssx[e0] + g0 * s;
                int nss1 = ssx[e1] + g1 * s;
                if (use_l3) {
                    if (iabs(nss0) > cap0 - nes0) continue;
                    if (iabs(nss1) > cap1 - nes1) continue;
                }
                bool bad = false;
                Bx[pi] -= q; Ax[pi] -= s;
                if (viol(Bx[pi], Ax[pi])) bad = true;
                int nt = 0;
                if (!bad && q) {
                    for (int t = 0; t < nn; ++t) {
                        int j = nbs[t].j;
                        Bx[j] -= q * nbs[t].q;
                        Ax[j] -= s * nbs[t].s;
                        ++nt;
                        if (viol(Bx[j], Ax[j])) { bad = true; break; }
                    }
                }
                if (!bad && q) {
                    for (int k = 0; k < n_nz; ++k) {
                        int w2 = nz_w[k];
                        int dq = (int)dQw[w2] - q * nz_q[k];
                        int rs = (int)rSw[w2] - s * nz_s[k];
                        int ar = iabs(rs);
                        if (dq < ar || (parity && ((dq - ar) & 1))) { bad = true; break; }
                    }
                }
                if (!bad) {
                    int old_es0 = esx[e0], old_es1 = esx[e1];
                    int old_ss0 = ssx[e0], old_ss1 = ssx[e1];
                    esx[e0] = nes0; esx[e1] = nes1;
                    ssx[e0] = nss0; ssx[e1] = nss1;
                    for (int t = 0; t < cn; ++t) {
                        int e = ce[t];
                        if (esx[e] != capx[e] || ssx[e] != 0) { bad = true; break; }
                    }
                    if (!bad) {
                        qv[pi] = q; sv[pi] = s; sv_pos[pos] = s;
                        tot += q;
                        bool old2 = two; if (q == 2) two = true;
                        int old_nnz = n_nz;
                        if (q) { nz_w[n_nz] = w; nz_q[n_nz] = q; nz_s[n_nz] = s; ++n_nz; }
                        for (int ke = 0; ke < n_keq; ++ke)
                            keq_acc[ke] += keq_c[ke][pos] * (__int128)(keq_is_s[ke] ? s : q);
                        rec(pos + 1);
                        for (int ke = 0; ke < n_keq; ++ke)
                            keq_acc[ke] -= keq_c[ke][pos] * (__int128)(keq_is_s[ke] ? s : q);
                        n_nz = old_nnz;
                        two = old2;
                        tot -= q;
                    }
                    esx[e0] = old_es0; esx[e1] = old_es1;
                    ssx[e0] = old_ss0; ssx[e1] = old_ss1;
                }
                for (int t = nt - 1; t >= 0; --t) {
                    int j = nbs[t].j;
                    Bx[j] += q * nbs[t].q;
                    Ax[j] += s * nbs[t].s;
                }
                Bx[pi] += q; Ax[pi] += s;
            }
        }
    };

    Gen gen{};
    gen.g = &g; gen.st = &st; gen.out = &out;
    gen.x = x; gen.n = n; gen.parity = parity; gen.use_l3 = use_l3;
    gen.gord = gord; gen.doms = doms; gen.ndom = ndom; gen.capx = capx;
    gen.close_e = close_e; gen.close_n = close_n; gen.nbrs = nbrs; gen.nnbr = nnbr;
    gen.eq_at_pos = eq_at_pos; gen.eq_len = eq_len; gen.eq_var = eq_var;
    gen.eq_coef = eq_coef; gen.eq_rhs = eq_rhs;
    gen.n_keq = n_keq; gen.keq_is_s = keq_is_s; gen.keq_c = keq_c;
    gen.keq_rhs = keq_rhs; gen.keq_suf_min = keq_suf_min; gen.keq_suf_max = keq_suf_max;
    for (int i = 0; i < n; ++i) {
        int w = st.placed[i];
        gen.Bx[i] = 4 - g.Mq[x][w];
        gen.Ax[i] = -g.G[x][w];
    }
    gen.rec(0);
}

// Fast border check using symmetric half-loop (returns exact dx via out_dx128 if non-null!).
static bool check_child_proj_r4(ParentProj& pp, const State<7>& st, int xorb, const Child<42>& row, int t,
                                __int128* out_dx128 = nullptr, int64_t* out_cP = nullptr) {
    const auto& g = *st.gm;
    const auto& p = g.P[t];
    const int n = st.n;
    int64_t c[ParentProj::MAXN];
    for (int a = 0; a < n; ++a) {
        int oa = st.placed[a];
        int64_t Xb = (p.kind == 0) ? row.s[a] : row.q[a];
        c[a] = g.C(p, xorb, oa) + (int64_t)p.coeff * Xb;
    }
    const int64_t delta = g.C(p, xorb, xorb);
    const bool need_sq = g_use_corank0_sq && (pp.rP + 1 == p.rmax) && (p.rmax > 0);
    // m=7 M_sS exact perfect square (Note 82 section 4.1): t == kProjSS with
    // rmax == 15 uniquely identifies the m=7 M_sS (m=2: rmax 0, m=11: rmax 44).
    const bool need_msS_sq =
        g_use_msS_exact_sq && (t == kProjSS) && (pp.rP + 1 == p.rmax) && (p.rmax == 15);
    // v5: W15 Hasse child gate fires at m=7 M_sS (t == kProjSS, rmax == 15)
    // when the rank raise lands in {13, 14, 15} (corank 2/1/0 verdicts).
    const bool need_hasse_w15 =
        hasse_w15_on() && (t == kProjSS) && (p.rmax == 15) &&
        (pp.rP + 1 >= 13) && (pp.rP + 1 <= 15);
    const bool need_out = (out_dx128 != nullptr || out_cP != nullptr);

    if (pp.use_i128 && pp.rP > 0 && pp.parent_ok &&
        (need_sq || need_out || need_msS_sq || need_hasse_w15)) {
        const int r = pp.rP;
        int64_t cP[ParentProj::MAXR];
        for (int a = 0; a < r; ++a) cP[a] = c[pp.P[a]];

        bool ovf = false;
        for (int fi = 0; fi < pp.nF; ++fi) {
            __int128 acc;
            if (__builtin_mul_overflow(pp.ker_f128[fi], (__int128)c[pp.F[fi]], &acc)) { ovf = true; break; }
            for (int a = 0; a < r; ++a) {
                if (cP[a] == 0) continue;
                __int128 term;
                if (__builtin_mul_overflow(pp.ker_P128[fi][a], (__int128)cP[a], &term)) { ovf = true; break; }
                if (__builtin_add_overflow(acc, term, &acc)) { ovf = true; break; }
            }
            if (ovf) break;
            if (acc != 0) { ++gstat.killed_ker; return false; }
        }

        if (!ovf) {
            __int128 quad = 0;
            for (int i = 0; i < r; ++i) {
                int64_t ci = cP[i];
                if (ci == 0) continue;
                __int128 ci2, term;
                if (__builtin_mul_overflow((__int128)ci, (__int128)ci, &ci2)) { ovf = true; break; }
                if (__builtin_mul_overflow(pp.adj128[i][i], ci2, &term)) { ovf = true; break; }
                if (__builtin_add_overflow(quad, term, &quad)) { ovf = true; break; }
                __int128 row_s = 0;
                const __int128* row_adj = pp.adj128[i];
                for (int j = i + 1; j < r; ++j) {
                    int64_t cj = cP[j];
                    if (cj == 0) continue;
                    __int128 t2;
                    if (__builtin_mul_overflow(row_adj[j], (__int128)cj, &t2)) { ovf = true; break; }
                    if (__builtin_add_overflow(row_s, t2, &row_s)) { ovf = true; break; }
                }
                if (ovf) break;
                if (row_s != 0) {
                    __int128 two, t2;
                    if (__builtin_mul_overflow(row_s, (__int128)ci, &t2)) { ovf = true; break; }
                    if (__builtin_mul_overflow(t2, (__int128)2, &two)) { ovf = true; break; }
                    if (__builtin_add_overflow(quad, two, &quad)) { ovf = true; break; }
                }
            }
            if (!ovf) {
                __int128 scaled, dx;
                if (!__builtin_mul_overflow(pp.D128, (__int128)delta, &scaled) &&
                    !__builtin_sub_overflow(scaled, quad, &dx)) {
                    ++gstat.adjugate_checks;
                    ++g_fast_ok;
                    note_i128(dx);
                    if (dx < 0) return false;
                    if (dx > 0) {
                        if (r + 1 > pp.rmax) return false;
                        if (need_sq && !is_prime_to_lam_sq_u128_fast((unsigned __int128)dx, p.lam)) {
                            ++g_killed_corank0_sq;
                            return false;
                        }
                        if (need_msS_sq && !is_exact_sq_u128((unsigned __int128)dx)) {
                            ++g_killed_msS_exact_sq;
                            return false;
                        }
                        // v5 checkpoint (b): child rank raise 12->13 / 13->14 /
                        // 14->15 W15 verdict on the parent minors + dx.
                        if (need_hasse_w15) {
                            int hcode = W15_ACCEPT;
                            if (!w15_child_ok(pp, nullptr, &dx, &hcode)) {
                                w15_count_kill(hcode);
                                ++g_hasse_child_kills;
                                return false;
                            }
                        }
                    }
                    if (out_dx128) *out_dx128 = dx;
                    if (out_cP) for (int a = 0; a < r; ++a) out_cP[a] = cP[a];
                    return true;
                }
            }
        }
    }

    if (!pp.check_border(c, delta)) return false;
    // v5 checkpoint (b), GMP fallback: exact dx over mpz, then the W15 child
    // rank-raise gate (identical semantics to the i128 fast path above).
    if (need_hasse_w15 && pp.rP > 0) {
        if (pp.use_i128) {
            mpz_dx_from_i128_pp(pp, c, delta);
            if (mpz_sgn(GSYL->z_dx) > 0) {
                int hcode = W15_ACCEPT;
                if (!w15_child_ok(pp, GSYL->z_dx, nullptr, &hcode)) {
                    w15_count_kill(hcode);
                    ++g_hasse_child_kills;
                    return false;
                }
            }
        } else if (mpz_sgn(pp.delta_x) > 0) {
            int hcode = W15_ACCEPT;
            if (!w15_child_ok(pp, pp.delta_x, nullptr, &hcode)) {
                w15_count_kill(hcode);
                ++g_hasse_child_kills;
                return false;
            }
        }
    }
    if ((need_sq || need_msS_sq) && pp.rP > 0) {
        if (pp.use_i128) {
            const int r = pp.rP;
            mpz_set_si(GSYL->z_num, 0);
            for (int i = 0; i < r; ++i) {
                int64_t ci = c[pp.P[i]];
                if (ci == 0) continue;
                for (int j = 0; j < r; ++j) {
                    int64_t cj = c[pp.P[j]];
                    if (cj == 0) continue;
                    GSYL->set_i128(GSYL->tmp, pp.adj128[i][j]);
                    mpz_mul_si(GSYL->tmp, GSYL->tmp, (long)(ci * cj));
                    mpz_add(GSYL->z_num, GSYL->z_num, GSYL->tmp);
                }
            }
            GSYL->set_i128(GSYL->z_D, pp.D128);
            mpz_mul_si(GSYL->z_dx, GSYL->z_D, (long)delta);
            mpz_sub(GSYL->z_dx, GSYL->z_dx, GSYL->z_num);
            if (mpz_sgn(GSYL->z_dx) > 0) {
                if (need_sq && !GSYL->is_prime_to_lam_sq_mpz(GSYL->z_dx, p.lam)) {
                    ++g_killed_corank0_sq;
                    return false;
                }
                if (need_msS_sq && !mpz_perfect_square_p(GSYL->z_dx)) {
                    ++g_killed_msS_exact_sq;
                    return false;
                }
            }
        } else if (mpz_sgn(pp.delta_x) > 0) {
            if (need_sq && !GSYL->is_prime_to_lam_sq_mpz(pp.delta_x, p.lam)) {
                ++g_killed_corank0_sq;
                return false;
            }
            if (need_msS_sq && !mpz_perfect_square_p(pp.delta_x)) {
                ++g_killed_msS_exact_sq;
                return false;
            }
        }
    }
    if (need_out && pp.use_i128) {
        const int r = pp.rP;
        if (out_cP) for (int a = 0; a < r; ++a) out_cP[a] = c[pp.P[a]];
        __int128 quad = 0;
        for (int i = 0; i < r; ++i) {
            __int128 acc = 0;
            for (int j = 0; j < r; ++j) acc += pp.adj128[i][j] * (__int128)c[pp.P[j]];
            quad += (__int128)c[pp.P[i]] * acc;
        }
        if (out_dx128) *out_dx128 = pp.D128 * (__int128)delta - quad;
    }
    return true;
}

// Compute v = adj128 * cP ONLY for rows that already survived all filters!
static inline void compute_v128_from_cP(const ParentProj& pp, const int64_t* cP, __int128* v_out) {
    const int r = pp.rP;
    for (int i = 0; i < r; ++i) {
        __int128 acc = 0;
        const __int128* row_adj = pp.adj128[i];
        for (int j = 0; j < r; ++j) {
            int64_t cj = cP[j];
            if (cj != 0) acc += row_adj[j] * (__int128)cj;
        }
        v_out[i] = acc;
    }
}

struct PreX {
    int64_t cP[2][ParentProj::MAXR]{};
    __int128 v[2][ParentProj::MAXR]{};
    __int128 dx[2]{};
    int rowsum = 0, esum0 = 0, esum1 = 0, ssum0 = 0, ssum1 = 0;
};

struct PreM {
    int64_t cP[2][ParentProj::MAXR]{};
    __int128 dmx[2]{};
    int rowsum = 0, esum0 = 0, esum1 = 0, ssum0 = 0, ssum1 = 0;
};

// Expand node on projectors [0 .. n_proj-1], preparing sQ/sS BEFORE enumerate_rows_r4 so exact Z kernel
// interval pruning fires inside enumerate_rows_r4! Also runs laws_ok AFTER hensel + sQ/sS (12x fewer calls).
static void expand_node_r4(const State<7>& st, int xorb, SearchMode mode, const HierInfo& hier,
                           bool prepared[4], int n_proj, vector<Child<42>>& accepted,
                           bool count_stats, F7Info* shared_f7 = nullptr, bool f7_ready = false,
                           vector<PreX>* out_px = nullptr, vector<PreM>* out_pm = nullptr) {
    using Ch = Child<42>;
    accepted.clear();
    if (out_px) out_px->clear();
    if (out_pm) out_pm->clear();

    // v5 checkpoint (a): kill the ENTIRE expansion up front when the parent's
    // own M_sS pivot block (rank 13/14/15) cannot embed in W15 - before any
    // row enumeration, before the F_7 build. Only at m=7 (sS rmax == 15).
    if (hasse_w15_on() && st.gm->P[kProjSS].rmax == 15) {
        if (!prepared[1]) {
            prepare_parent_proj(*GPROJ[1], st, 1);
            prepared[1] = true;
        }
        int hcode = W15_ACCEPT;
        if (!w15_parent_ok(*GPROJ[1], &hcode)) {
            w15_count_kill(hcode);
            ++g_hasse_parent_kills;
            return;
        }
    }

    F7Info local_f7;
    F7Info* f7p = nullptr;
    if (mode >= MODE_II) {
        f7p = shared_f7 ? shared_f7 : &local_f7;
        if (!f7_ready) build_f7(st, xorb, mode >= MODE_III, *f7p);
        else rebind_f7_x(*f7p, st, xorb);
    }

    // Prepare sQ (0) and sS (1) BEFORE enumerate_rows_r4 to unlock exact Z kernel pruning!
    const ParentProj* ppQ = nullptr;
    const ParentProj* ppS = nullptr;
    if (g_inline_zker && n_proj >= 2) {
        for (int t = 0; t < 2; ++t) {
            if (!prepared[t]) {
                prepare_parent_proj(*GPROJ[t], st, t);
                prepared[t] = true;
            }
        }
        ppQ = GPROJ[0];
        ppS = GPROJ[1];
    }

    vector<Ch> raw;
    enumerate_rows_r4(st, xorb, true, mode >= MODE_III, f7p, hier, ppQ, ppS, raw);
    if (count_stats) gstat.raw += raw.size();
    accepted.reserve(raw.size());
    if (out_px) out_px->reserve(raw.size());
    if (out_pm) out_pm->reserve(raw.size());

    const auto& g = *st.gm;
    const int n = st.n;
    const int ex0 = g.lines[xorb][0], ex1 = g.lines[xorb][1];

    for (const auto& row : raw) {
        if (mode >= MODE_II && !r13_border(*f7p, row)) {
            if (count_stats) ++gstat.killed_f7;
            continue;
        }
        if (mode >= MODE_III && !hensel_border(*f7p, row)) continue;

        PreX px_tmp{};
        PreM pm_tmp{};
        bool cd_ok = true;
        for (int t = 0; t < n_proj; ++t) {
            if (!prepared[t]) {
                prepare_parent_proj(*GPROJ[t], st, t);
                prepared[t] = true;
            }
            if (t < 2 && out_px) {
                if (!check_child_proj_r4(*GPROJ[t], st, xorb, row, t, &px_tmp.dx[t], px_tmp.cP[t])) {
                    cd_ok = false; break;
                }
            } else if (t < 2 && out_pm) {
                if (!check_child_proj_r4(*GPROJ[t], st, xorb, row, t, &pm_tmp.dmx[t], pm_tmp.cP[t])) {
                    cd_ok = false; break;
                }
            } else {
                if (!check_child_proj_r4(*GPROJ[t], st, xorb, row, t)) {
                    cd_ok = false; break;
                }
            }
        }
        if (!cd_ok) {
            if (count_stats) ++gstat.killed_cd;
            continue;
        }
        // Run laws_ok LAST (after r13 + hensel + sQ/sS kill >92% of rows)!
        if (!laws_ok(st, xorb, row, mode >= MODE_III, hier)) {
            if (count_stats) ++gstat.killed_laws;
            continue;
        }

        if (out_px || out_pm) {
            int rsum = 0, e0 = 0, e1 = 0, s0 = 0, s1 = 0;
            for (int a = 0; a < n; ++a) {
                int qa = row.q[a];
                if (!qa) continue;
                rsum += qa;
                int w = st.placed[a];
                if (g.E[ex0][w]) { e0 += qa; s0 += g.gv[ex0][w] * (int)row.s[a]; }
                if (g.E[ex1][w]) { e1 += qa; s1 += g.gv[ex1][w] * (int)row.s[a]; }
            }
            if (out_px) {
                px_tmp.rowsum = rsum; px_tmp.esum0 = e0; px_tmp.esum1 = e1;
                px_tmp.ssum0 = s0; px_tmp.ssum1 = s1;
                out_px->push_back(px_tmp);
            }
            if (out_pm) {
                pm_tmp.rowsum = rsum; pm_tmp.esum0 = e0; pm_tmp.esum1 = e1;
                pm_tmp.ssum0 = s0; pm_tmp.ssum1 = s1;
                out_pm->push_back(pm_tmp);
            }
        }
        accepted.push_back(row);
    }
    if (count_stats) gstat.accepted += accepted.size();
}

static void sort_rows(vector<Child<42>>& rows, int n) {
    std::sort(rows.begin(), rows.end(), [&](const Child<42>& a, const Child<42>& b) {
        for (int i = 0; i < n; ++i) {
            if (a.q[i] != b.q[i]) return a.q[i] < b.q[i];
            if (a.s[i] != b.s[i]) return a.s[i] < b.s[i];
        }
        return false;
    });
}

static void expand_from_carried(const State<7>& st, int xorb, SearchMode mode, const HierInfo& hier,
                                const vector<Child<42>>& carried, vector<Child<42>>& accepted) {
    accepted.clear();
    if (carried.empty()) return;
    ++g_carried_d3_nodes;
    const auto& g = *st.gm;
    const int n = st.n;           // includes newly placed mate `x` at index n-1!
    const int x_prev = st.placed[n - 1];
    F7Info f7;
    if (mode >= MODE_II) build_f7(st, xorb, mode >= MODE_III, f7);
    bool prepared[4] = {false, false, false, false};
    // v5 checkpoint (a): same early parent gate on the carried-mate path.
    if (hasse_w15_on() && st.gm->P[kProjSS].rmax == 15) {
        prepare_parent_proj(*GPROJ[1], st, 1);
        prepared[1] = true;
        int hcode = W15_ACCEPT;
        if (!w15_parent_ok(*GPROJ[1], &hcode)) {
            w15_count_kill(hcode);
            ++g_hasse_parent_kills;
            return;
        }
    }
    accepted.reserve(carried.size());
    for (const auto& row : carried) {
        // Exact (U)/(S) parity & lower-bound check when q(x_prev, xorb) != 0 (star/single_arc):
        const int qxm = row.q[n - 1];
        const int sxm = row.s[n - 1];
        if (qxm != 0) {
            bool u_ok = true;
            for (int i = 0; i < n - 1; ++i) {
                int w = st.placed[i];
                if (row.q[i] != 0) {
                    int dq = (int)st.dQ[x_prev][w] - qxm * (int)row.q[i];
                    int rs = (int)st.rS[x_prev][w] - sxm * (int)row.s[i];
                    int ar = iabs(rs);
                    if (dq < ar || ((dq - ar) & 1)) { u_ok = false; break; }
                }
                if (st.Q[x_prev][w] != 0) {
                    int dq = 4 - g.Mq[xorb][w] - (int)row.q[i];
                    int rs = -g.G[xorb][w] - (int)row.s[i];
                    for (int j = 0; j < n; ++j) {
                        if (row.q[j]) {
                            int u = st.placed[j];
                            dq -= (int)row.q[j] * (int)st.Q[u][w];
                            rs -= (int)row.s[j] * (int)st.S[u][w];
                        }
                    }
                    int ar = iabs(rs);
                    if (dq < ar || ((dq - ar) & 1)) { u_ok = false; break; }
                }
            }
            if (!u_ok) continue;
        }
        if (mode >= MODE_II && !r13_border(f7, row)) continue;
        if (mode >= MODE_III && !hensel_border(f7, row)) continue;
        bool cd_ok = true;
        for (int t = 0; t < 4; ++t) {
            if (!prepared[t]) {
                prepare_parent_proj(*GPROJ[t], st, t);
                prepared[t] = true;
            }
            if (!check_child_proj_r4(*GPROJ[t], st, xorb, row, t)) {
                cd_ok = false; break;
            }
        }
        if (!cd_ok) continue;
        if (!laws_ok(st, xorb, row, mode >= MODE_III, hier)) continue;
        accepted.push_back(row);
    }
    sort_rows(accepted, st.n);
}

static void filter_mate_sylvester_r4(const State<7>& st, int xorb, int mxorb, SearchMode mode,
                                     const HierInfo& hier, bool prepared[4], F7Info* shared_f7,
                                     bool f7_ready, vector<Child<42>>& accepted_x, vector<PreX>& px,
                                     vector<vector<Child<42>>>* out_carry) {
    if (accepted_x.empty()) return;
    const auto& g = *st.gm;
    const int n = st.n;
    const int n_sylv = (g.P[0].rmax == 15) ? 2 : 0;
    const bool allow_q1 = (hier.tier < 2);

    // 1. Expand mate `mxorb` on `st` reusing `shared_f7` and `GPROJ[0..1]`:
    vector<Child<42>> cand_mx;
    vector<PreM> pm;
    const int mx_nproj = g_lazy_rsrq ? 2 : 4;
    if (g_mate_sylv_mode == 1) {
        expand_node_r4(st, mxorb, MODE_I, hier, prepared, mx_nproj, cand_mx, false, nullptr, false, nullptr, &pm);
    } else {
        expand_node_r4(st, mxorb, mode, hier, prepared, mx_nproj, cand_mx, false, shared_f7, f7_ready, nullptr, &pm);
    }

    if (cand_mx.empty()) {
        g_killed_mate_sylv += accepted_x.size();
        accepted_x.clear();
        if (g_lazy_rsrq && !prepared[2]) ++g_skipped_rsrq_prep;
        return;
    }

    const size_t kx = accepted_x.size();
    const size_t km = cand_mx.size();
    const bool all_i128 = (n_sylv == 2) && GPROJ[0]->use_i128 && GPROJ[1]->use_i128;

    // Now compute v_x = adj128 * cP ONLY on the surviving accepted_x (and only when cand_mx is non-empty)!
    if (all_i128) {
        for (size_t i = 0; i < kx; ++i) {
            compute_v128_from_cP(*GPROJ[0], px[i].cP[0], px[i].v[0]);
            compute_v128_from_cP(*GPROJ[1], px[i].cP[1], px[i].v[1]);
        }
    }

    const int64_t mu_base[2] = { g.C(g.P[0], xorb, mxorb), g.C(g.P[1], xorb, mxorb) };
    const int coeff0 = g.P[0].coeff, coeff1 = g.P[1].coeff;
    const int ex0 = g.lines[xorb][0], ex1 = g.lines[xorb][1];
    const int gx0 = g.gv[ex0][xorb], gx1 = g.gv[ex1][xorb];
    const int gmx0 = g.gv[ex0][mxorb], gmx1 = g.gv[ex1][mxorb];
    const int unpl0 = g.PER - (int)st.ecount[ex0] - 2;
    const int unpl1 = g.PER - (int)st.ecount[ex1] - 2;
    const int rem_unpl_all = 42 - n - 2;

    vector<int8_t> mx_rsrq_ok(km, g_lazy_rsrq ? (int8_t)-1 : (int8_t)1);
    auto check_rsrq_row = [&](int orb, const Child<42>& row) -> bool {
        for (int t = 2; t < 4; ++t) {
            if (!prepared[t]) {
                prepare_parent_proj(*GPROJ[t], st, t);
                prepared[t] = true;
            }
            if (!check_child_proj_r4(*GPROJ[t], st, orb, row, t)) return false;
        }
        return true;
    };

    const int n_xm = allow_q1 ? 3 : 1;
    const int q_xm_tab[3] = {0, 1, 1};
    const int s_xm_tab[3] = {0, 1, -1};

    vector<Child<42>> kept;
    kept.reserve(kx);
    if (out_carry) { out_carry->clear(); out_carry->reserve(kx); }

    const ParentProj& pp0 = *GPROJ[0];
    const ParentProj& pp1 = *GPROJ[1];
    const int r0 = pp0.rP, r1 = pp1.rP;
    const int rmax0 = g.P[0].rmax, rmax1 = g.P[1].rmax;
    const int lam0 = g.P[0].lam, lam1 = g.P[1].lam;

    // msS_exact is true only for the m=7 M_sS projector (rmax1 == 15 at
    // t == kProjSS is m=7-specific); the exact perfect-square law is NOT
    // applied to M_sQ (its b_Q-odd analogue is still PENDING, Note 82 4.1).
    const bool msS_exact_r15 = g_use_msS_exact_sq && (rmax1 == 15) && (g.P[kProjSS].kind == 0);
    // v5: W15 pair gates fire on the m=7 M_sS call only (pp1 = GPROJ[1] = sS;
    // kind 0 with rmax 15 is the m=7 sS projector; M_sQ stays out of scope).
    const bool w15_sS = hasse_w15_on() && (rmax1 == 15) && (g.P[kProjSS].kind == 0);
    auto sylv_check_proj = [&](const ParentProj& pp, int r, int rmax, int lam,
                               __int128 dx, __int128 dmx, __int128 beta, bool msS_exact,
                               bool w15) -> bool {
        if (bitlen_i128(dx) <= 61 && bitlen_i128(dmx) <= 61 && bitlen_i128(beta) <= 61) {
            __int128 num = dx * dmx - beta * beta;
            if (num < 0) return false;
            if (num == 0) {
                if (dx > 0 || dmx > 0) {
                    if (r + 1 > rmax) return false;
                    // v5 checkpoint (c): the pair raises the rank by exactly 1;
                    // the new Bareiss minor is the positive border determinant
                    // (the other orbit is dependent, so it is no pivot).
                    if (w15 && r + 1 >= 13 && r + 1 <= 15) {
                        __int128 dnew = (dx > 0) ? dx : dmx;
                        int hcode = W15_ACCEPT;
                        if (!w15_child_ok(pp, nullptr, &dnew, &hcode)) {
                            w15_count_kill(hcode);
                            ++g_hasse_pair_kills;
                            return false;
                        }
                    }
                }
                return true;
            }
            if (r + 2 > rmax) return false;
            // v5: the Sylvester quotient num/D is the new last Bareiss minor
            // det(M|_{P u {x, mx}}) of the nested chain P < P+{x} < P+{x,mx}
            // (x is placed first, so dx is the intermediate minor).
            const __int128 d15 = num / pp.D128;
            if ((g_use_corank0_sq || msS_exact) && (r + 2 == rmax)) {
                if (g_use_corank0_sq && !is_prime_to_lam_sq_u128_fast((unsigned __int128)d15, lam))
                    return false;
                if (msS_exact && !is_exact_sq_u128((unsigned __int128)d15)) {
                    ++g_killed_msS_exact_sq;
                    return false;
                }
            }
            if (w15 && r + 2 >= 13 && r + 2 <= 15) {
                int hcode = W15_ACCEPT;
                if (!w15_pair_ok(pp, &dx, nullptr, &d15, nullptr, &hcode)) {
                    w15_count_kill(hcode);
                    ++g_hasse_pair_kills;
                    return false;
                }
            }
            return true;
        } else {
            GSYL->set_i128(GSYL->z_dx, dx);
            GSYL->set_i128(GSYL->z_dmx, dmx);
            GSYL->set_i128(GSYL->z_beta, beta);
            mpz_mul(GSYL->z_num, GSYL->z_dx, GSYL->z_dmx);
            mpz_submul(GSYL->z_num, GSYL->z_beta, GSYL->z_beta);
            int sgn = mpz_sgn(GSYL->z_num);
            if (sgn < 0) return false;
            if (sgn == 0) {
                if (mpz_sgn(GSYL->z_dx) > 0 || mpz_sgn(GSYL->z_dmx) > 0) {
                    if (r + 1 > rmax) return false;
                    // v5 checkpoint (c), GMP path: single-raise pair gate.
                    if (w15 && r + 1 >= 13 && r + 1 <= 15) {
                        const mpz_t& dnew =
                            (mpz_sgn(GSYL->z_dx) > 0) ? (const mpz_t&)GSYL->z_dx
                                                      : (const mpz_t&)GSYL->z_dmx;
                        int hcode = W15_ACCEPT;
                        if (!w15_child_ok(pp, dnew, nullptr, &hcode)) {
                            w15_count_kill(hcode);
                            ++g_hasse_pair_kills;
                            return false;
                        }
                    }
                }
                return true;
            }
            if (r + 2 > rmax) return false;
            GSYL->set_i128(GSYL->z_D, pp.D128);
            mpz_fdiv_qr(GSYL->z_q, GSYL->z_r, GSYL->z_num, GSYL->z_D);
            if (mpz_sgn(GSYL->z_r) != 0) std::abort();
            if (w15 && r + 2 >= 13 && r + 2 <= 15) {
                int hcode = W15_ACCEPT;
                if (!w15_pair_ok(pp, nullptr, GSYL->z_dx, nullptr, GSYL->z_q, &hcode)) {
                    w15_count_kill(hcode);
                    ++g_hasse_pair_kills;
                    return false;
                }
            }
            if ((g_use_corank0_sq || msS_exact) && (r + 2 == rmax)) {
                if (g_use_corank0_sq && !GSYL->is_prime_to_lam_sq_mpz(GSYL->z_q, lam)) return false;
                if (msS_exact && !mpz_perfect_square_p(GSYL->z_q)) {
                    ++g_killed_msS_exact_sq;
                    return false;
                }
            }
            return true;
        }
    };

    for (size_t i = 0; i < kx; ++i) {
        const auto& rx = accepted_x[i];
        const auto& pxi = px[i];
        int8_t rx_rsrq = g_lazy_rsrq ? (int8_t)-1 : (int8_t)1;
        vector<Child<42>> valid_mates;

        for (size_t j = 0; j < km; ++j) {
            if (mx_rsrq_ok[j] == 0) continue;
            const auto& rm = cand_mx[j];
            const auto& pmj = pm[j];

            int dot_q = 0, dot_s = 0;
            bool row_bad = false;
            for (int a = 0; a < n; ++a) {
                int qx = rx.q[a], qm = rm.q[a];
                if (qx && qm) {
                    if (qx == 2 && qm == 2) { row_bad = true; break; }
                    dot_q += qx * qm;
                    if (dot_q > 2) { row_bad = true; break; }
                    dot_s += (int)rx.s[a] * (int)rm.s[a];
                }
            }
            if (row_bad) continue;

            bool any_xm_l3 = false;
            bool xm_ok[3] = {false, false, false};
            for (int k = 0; k < n_xm; ++k) {
                int qxm = q_xm_tab[k], sxm = s_xm_tab[k];
                int dq = 2 - qxm - dot_q;
                if (dq < 0) continue;
                int rs = -sxm - dot_s;
                int ars = iabs(rs);
                if (dq < ars || ((dq - ars) & 1)) continue;
                if (qxm == 1) {
                    if (pxi.rowsum + 1 > g.ROWTOT || pmj.rowsum + 1 > g.ROWTOT) continue;
                    if (pxi.esum0 + 1 > 2 || pxi.esum1 + 1 > 2) continue;
                    if (pmj.esum0 + 1 > 2 || pmj.esum1 + 1 > 2) continue;
                    if (iabs(pxi.ssum0 + gmx0 * sxm) > 2 - (pxi.esum0 + 1)) continue;
                    if (iabs(pxi.ssum1 + gmx1 * sxm) > 2 - (pxi.esum1 + 1)) continue;
                    if (iabs(pmj.ssum0 + gx0 * sxm) > 2 - (pmj.esum0 + 1)) continue;
                    if (iabs(pmj.ssum1 + gx1 * sxm) > 2 - (pmj.esum1 + 1)) continue;
                } else {
                    if (unpl0 == 0 && (pxi.esum0 != 2 || pmj.esum0 != 2 || pxi.ssum0 != 0 || pmj.ssum0 != 0)) continue;
                    if (unpl1 == 0 && (pxi.esum1 != 2 || pmj.esum1 != 2 || pxi.ssum1 != 0 || pmj.ssum1 != 0)) continue;
                }
                if (rem_unpl_all == 0 && (pxi.rowsum + qxm != g.ROWTOT || pmj.rowsum + qxm != g.ROWTOT)) continue;
                xm_ok[k] = true;
                any_xm_l3 = true;
            }
            if (!any_xm_l3) continue;

            for (int a = 0; a < n; ++a) {
                int qsum = (int)rx.q[a] + (int)rm.q[a];
                if (!qsum && unpl0 >= 4 && unpl1 >= 4) continue;
                int w = st.placed[a];
                if ((int)st.rows[w] + qsum > g.ROWTOT) { row_bad = true; break; }
                bool h2 = (st.has2[w] != 0) || (rx.q[a] == 2) || (rm.q[a] == 2);
                int need0 = (4 - 2 * g.E[ex0][w]) - (int)st.esum[w][ex0] - qsum;
                if (need0 < 0) { row_bad = true; break; }
                int nss0 = (int)st.ssum[w][ex0] + gx0 * (int)rx.s[a] + gmx0 * (int)rm.s[a];
                if (iabs(nss0) > need0) { row_bad = true; break; }
                if (need0 > unpl0 + ((unpl0 > 0 && !h2) ? 1 : 0)) { row_bad = true; break; }

                int need1 = (4 - 2 * g.E[ex1][w]) - (int)st.esum[w][ex1] - qsum;
                if (need1 < 0) { row_bad = true; break; }
                int nss1 = (int)st.ssum[w][ex1] + gx1 * (int)rx.s[a] + gmx1 * (int)rm.s[a];
                if (iabs(nss1) > need1) { row_bad = true; break; }
                if (need1 > unpl1 + ((unpl1 > 0 && !h2) ? 1 : 0)) { row_bad = true; break; }
            }
            if (row_bad) continue;

            __int128 dot0 = 0, dot1 = 0;
            bool computed_dot0 = false, computed_dot1 = false;
            bool j_matched_any = false;
            for (int k = 0; k < n_xm; ++k) {
                if (!xm_ok[k]) continue;
                int qxm = q_xm_tab[k], sxm = s_xm_tab[k];
                if (all_i128) {
                    if (!computed_dot0) {
                        for (int a = 0; a < r0; ++a) dot0 += (__int128)pmj.cP[0][a] * pxi.v[0][a];
                        computed_dot0 = true;
                    }
                    int64_t mu0 = mu_base[0] + (int64_t)coeff0 * qxm;
                    __int128 beta0 = pp0.D128 * (__int128)mu0 - dot0;
                    if (!sylv_check_proj(pp0, r0, rmax0, lam0, pxi.dx[0], pmj.dmx[0], beta0, false,
                                         false))
                        continue;

                    if (!computed_dot1) {
                        for (int a = 0; a < r1; ++a) dot1 += (__int128)pmj.cP[1][a] * pxi.v[1][a];
                        computed_dot1 = true;
                    }
                    int64_t mu1 = mu_base[1] + (int64_t)coeff1 * sxm;
                    __int128 beta1 = pp1.D128 * (__int128)mu1 - dot1;
                    if (!sylv_check_proj(pp1, r1, rmax1, lam1, pxi.dx[1], pmj.dmx[1], beta1,
                                         msS_exact_r15, w15_sS))
                        continue;
                }

                if (rx_rsrq == -1) {
                    rx_rsrq = check_rsrq_row(xorb, rx) ? 1 : 0;
                    if (rx_rsrq == 0) break;
                }
                if (mx_rsrq_ok[j] == -1) {
                    mx_rsrq_ok[j] = check_rsrq_row(mxorb, rm) ? 1 : 0;
                    if (mx_rsrq_ok[j] == 0) break;
                }

                j_matched_any = true;
                if (out_carry) {
                    Child<42> ext = rm;
                    ext.q[n] = (int8_t)qxm;
                    ext.s[n] = (int8_t)sxm;
                    valid_mates.push_back(ext);
                } else {
                    break;
                }
            }
            if (rx_rsrq == 0) break;
            if (j_matched_any && !out_carry) {
                valid_mates.push_back(rm);
                break;
            }
        }

        if (!valid_mates.empty()) {
            kept.push_back(rx);
            if (out_carry) out_carry->push_back(std::move(valid_mates));
        } else {
            ++g_killed_mate_sylv;
        }
    }

    if (g_lazy_rsrq && !prepared[2]) ++g_skipped_rsrq_prep;

    if (out_carry && kept.size() > 1) {
        vector<size_t> idx(kept.size());
        for (size_t i = 0; i < idx.size(); ++i) idx[i] = i;
        std::sort(idx.begin(), idx.end(), [&](size_t ia, size_t ib) {
            const auto& a = kept[ia];
            const auto& b = kept[ib];
            for (int k = 0; k < n; ++k) {
                if (a.q[k] != b.q[k]) return a.q[k] < b.q[k];
                if (a.s[k] != b.s[k]) return a.s[k] < b.s[k];
            }
            return false;
        });
        vector<Child<42>> kept2;
        vector<vector<Child<42>>> carry2;
        kept2.reserve(kept.size());
        carry2.reserve(kept.size());
        for (size_t id : idx) {
            kept2.push_back(kept[id]);
            carry2.push_back(std::move((*out_carry)[id]));
        }
        accepted_x = std::move(kept2);
        *out_carry = std::move(carry2);
    } else {
        sort_rows(kept, n);
        accepted_x = std::move(kept);
    }
}

template <int M>
static bool cd08_block_r4(const Geom<M>& g, const int* idxs, int n, const int8_t* Q, const int8_t* S,
                          bool upper) {
    if (!cd08_block<M>(g, idxs, n, Q, S, upper)) return false;
    if (!g_use_corank0_sq && !g_use_msS_exact_sq) return true;
    constexpr int ORB = Geom<M>::ORB;
    vector<int64_t> mat((size_t)n * n);
    for (int t = 0; t < 4; ++t) {
        const auto& p = g.P[t];
        if (p.rmax <= 0 || n < p.rmax) continue;
        for (int a = 0; a < n; ++a) {
            int oa = idxs[a];
            for (int b = 0; b < n; ++b) {
                int ob = idxs[b];
                int64_t X = (p.kind == 0) ? S[oa * ORB + ob] : Q[oa * ORB + ob];
                mat[(size_t)a * n + b] = g.C(p, oa, ob) + (int64_t)p.coeff * X;
            }
        }
        int rk = 0;
        if (!GB->psd_rank(mat.data(), n, p.rmax, &rk)) return false;
        if (rk == p.rmax) {
            int last_k = -1;
            for (int k = 0; k < n; ++k) if (mpz_sgn(GB->A[k][k]) > 0) last_k = k;
            if (last_k < 0) std::abort();
            if (g_use_corank0_sq &&
                !GSYL->is_prime_to_lam_sq_mpz(GB->A[last_k][last_k], p.lam)) return false;
            // M_sS exact perfect square, m=7 only: t == kProjSS with rmax == 15
            // is the m=7 M_sS (m=2: rmax 0; m=11: rmax 44). GB->A[last_k][last_k]
            // is the exact last nonzero Bareiss diagonal pivot, i.e. the
            // nonzero leading principal minor det(M_sS,P,P) (PSD input, no row
            // swaps).
            if (g_use_msS_exact_sq && M == 7 && t == kProjSS && p.rmax == 15 &&
                !mpz_perfect_square_p(GB->A[last_k][last_k])) return false;
            // v5 checkpoint (d): full-block W15 corank-0 Hasse verdict. The
            // Bareiss leading principal minors D_1..D_15 along the recorded
            // pivot order are the untouched diagonal pivots GB->A[piv][piv].
            if (hasse_w15_on() && M == 7 && t == kProjSS && p.rmax == 15 && rk == 15) {
                HW.begin(15);
                for (int k = 1; k <= 15; ++k) {
                    int pk2 = g_psd_pivots[k - 1];
                    HW.setz(k, GB->A[pk2][pk2]);
                }
                int hcode = w15_verdict();
                if (hcode != W15_ACCEPT) {
                    w15_count_kill(hcode);
                    ++g_hasse_block_kills;
                    return false;
                }
            }
        }
    }
    return true;
}

static void dfs_fixed_r4(State<7>& st, const int* order, int order_len, int depth, int max_depth,
                         SearchMode mode, const HierInfo& hier, RootOut& out,
                         const vector<Child<42>>* carried_rows = nullptr) {
    using Ch = Child<42>;
    if (g_node_cap >= 0 && (int64_t)g_nodes_total >= g_node_cap) return;
    ++g_nodes_total;
    ++out.nodes;
    if (g_progress_every > 0 && (g_nodes_total % g_progress_every) == 0) {
        std::printf("PROGRESS nodes %llu depth %d\n", (unsigned long long)g_nodes_total, depth);
        std::fflush(stdout);
    }
    if (depth > out.maxd) out.maxd = depth;
    out.hist[depth < 8 ? depth : 7] += 1;

    int xorb = -1;
    vector<Ch> accepted;
    vector<vector<Ch>> next_carry;
    bool use_next_carry = false;
    bool terminal = false;

    if (depth >= order_len) {
        terminal = true;
        ++out.surv;
        xorb = -1;
    } else if (max_depth >= 0 && depth >= max_depth) {
        terminal = true;
        xorb = order[depth];
    } else {
        xorb = order[depth];
        if (carried_rows != nullptr) {
            expand_from_carried(st, xorb, mode, hier, *carried_rows, accepted);
        } else {
            bool prepared[4] = {false, false, false, false};
            const bool do_mate_sylv =
                (g_mate_sylv_mode > 0) && hier.active &&
                (g_sylv_all_strata || hier.tier >= 2) &&
                (depth + 1 < order_len) && (order[depth + 1] == (xorb ^ 1));
            if (do_mate_sylv) {
                F7Info shared_f7;
                vector<PreX> px;
                const int first_nproj = g_lazy_rsrq ? 2 : 4;
                expand_node_r4(st, xorb, mode, hier, prepared, first_nproj, accepted, true,
                               &shared_f7, false, &px, nullptr);
                if (!accepted.empty()) {
                    use_next_carry = g_carry_mate && (g_mate_sylv_mode == 2);
                    filter_mate_sylvester_r4(st, xorb, order[depth + 1], mode, hier, prepared,
                                             &shared_f7, mode >= MODE_II, accepted, px,
                                             use_next_carry ? &next_carry : nullptr);
                } else if (g_lazy_rsrq && !prepared[2]) {
                    ++g_skipped_rsrq_prep;
                }
            } else {
                expand_node_r4(st, xorb, mode, hier, prepared, 4, accepted, true);
                sort_rows(accepted, st.n);
            }
        }
    }
    hash_node(depth, xorb, terminal, st.n, accepted, out);
    if (terminal) return;
    for (size_t i = 0; i < accepted.size(); ++i) {
        const auto& row = accepted[i];
        State<7> saved = st;
        st.apply_pos(xorb, row.q, row.s);
        dfs_fixed_r4(st, order, order_len, depth + 1, max_depth, mode, hier, out,
                     use_next_carry ? &next_carry[i] : nullptr);
        st = saved;
        if (g_node_cap >= 0 && (int64_t)g_nodes_total >= g_node_cap) break;
    }
}

static void dfs_d1_r4(State<7>& st, SearchMode mode, const HierInfo& hier, int max_depth, RootOut& out) {
    using Ch = Child<42>;
    const auto& g = *st.gm;
    if (g_node_cap >= 0 && (int64_t)g_nodes_total >= g_node_cap) return;
    ++g_nodes_total;
    ++out.nodes;
    if (g_progress_every > 0 && (g_nodes_total % g_progress_every) == 0) {
        std::printf("PROGRESS nodes %llu depth 0\n", (unsigned long long)g_nodes_total);
        std::fflush(stdout);
    }
    out.hist[0] += 1;

    vector<int> tri = tri_order(g);
    if (max_depth == 0) {
        vector<Ch> empty;
        hash_node(0, tri[0], true, st.n, empty, out);
        return;
    }

    vector<GroupElem> stab0 = build_stab_r0(st);
    bool seen_orb[42] = {};
    struct Rep { int x; size_t sx; };
    vector<Rep> reps;
    size_t max_sx = 0;
    for (int x : tri) {
        if (seen_orb[x]) continue;
        size_t sx = 0;
        for (const auto& ge : stab0) { seen_orb[ge.o[x]] = true; if (ge.o[x] == x) ++sx; }
        if (sx > max_sx) max_sx = sx;
        reps.push_back(Rep{x, sx});
    }
    vector<int> cand_x;
    for (const auto& rep : reps) {
        if (rep.sx == max_sx) {
            cand_x.push_back(rep.x);
            if (cand_x.size() >= 6) break;
        }
    }

    bool prepared0[4] = {false, false, false, false};
    F7Info f7_0;
    bool f7_0_ready = false;
    int best_x0 = -1;
    vector<Ch> best_ch0;
    size_t best_cnt = (size_t)-1;
    for (int x : cand_x) {
        vector<Ch> ch;
        expand_node_r4(st, x, mode, hier, prepared0, 4, ch, true, &f7_0, f7_0_ready);
        f7_0_ready = (mode >= MODE_II);
        sort_rows(ch, st.n);
        vector<GroupElem> M0;
        for (const auto& ge : stab0) if (ge.o[x] == x) M0.push_back(ge);
        vector<Ch> red = reduce_by(ch, M0, st.placed, st.n, x);
        if (red.empty()) { best_x0 = x; best_ch0.clear(); best_cnt = 0; break; }
        if (red.size() < best_cnt) { best_cnt = red.size(); best_x0 = x; best_ch0 = std::move(red); }
    }

    hash_node(0, best_x0, false, st.n, best_ch0, out);
    if (best_ch0.empty()) return;

    vector<int> dyn_ord = dyn_tri_after(g, best_x0);
    vector<int> full_ord = {best_x0};
    for (int o : dyn_ord) full_ord.push_back(o);
    int x1 = full_ord[1];

    for (const auto& row0 : best_ch0) {
        if (g_node_cap >= 0 && (int64_t)g_nodes_total >= g_node_cap) break;
        State<7> saved0 = st;
        st.apply_pos(best_x0, row0.q, row0.s);

        ++g_nodes_total;
        ++out.nodes;
        if (1 > out.maxd) out.maxd = 1;
        out.hist[1] += 1;

        if (max_depth == 1) {
            vector<Ch> empty;
            hash_node(1, x1, true, st.n, empty, out);
            st = saved0;
            continue;
        }

        vector<GroupElem> M1;
        for (const auto& ge : stab0) {
            if (ge.o[best_x0] != best_x0 || ge.o[x1] != x1) continue;
            bool ok = true;
            for (int w = 0; w < 12; ++w) {
                int gw = ge.o[w];
                if (st.Q[best_x0][gw] != st.Q[best_x0][w] ||
                    (int)ge.eta[best_x0] * (int)ge.eta[w] * (int)st.S[best_x0][gw] != (int)st.S[best_x0][w]) {
                    ok = false; break;
                }
            }
            if (ok) M1.push_back(ge);
        }

        bool prepared1[4] = {false, false, false, false};
        vector<Ch> ch1;
        expand_node_r4(st, x1, mode, hier, prepared1, 4, ch1, true);
        sort_rows(ch1, st.n);
        vector<Ch> red1 = reduce_by(ch1, M1, st.placed, st.n, x1);
        hash_node(1, x1, false, st.n, red1, out);

        for (const auto& row1 : red1) {
            if (g_node_cap >= 0 && (int64_t)g_nodes_total >= g_node_cap) break;
            if (g_max_d2_visits >= 0 && g_d2_visits >= g_max_d2_visits) break;
            ++g_d2_visits;
            State<7> saved1 = st;
            st.apply_pos(x1, row1.q, row1.s);
            dfs_fixed_r4(st, full_ord.data(), (int)full_ord.size(), 2, max_depth, mode, hier, out);
            st = saved1;
        }
        st = saved0;
    }
}


// ---------------------------------------------------------------------------
// v5 selftest: exact W15 Hasse module arithmetic (zero floating-point).
// ---------------------------------------------------------------------------
// The verdict machinery reads g_hasse_p27 / g_hasse_full, and the CLI flags
// are parsed before the selftest runs; save and restore them around the body.
static bool selftest_r5_impl() {
    uint64_t rng = 0x517CC1B727220A95ULL;

    // (1) hil2/hil7 i128 fast path vs GMP path on random nonzero signed pairs.
    for (int tr = 0; tr < 400; ++tr) {
        rng = mix64(rng);
        __int128 a = (__int128)(int64_t)(uint64_t)rng;
        rng = mix64(rng);
        a = a * ((__int128)((rng % 100000) + 1)) + (__int128)((rng >> 32) % 977);
        rng = mix64(rng);
        __int128 b = (__int128)(int64_t)(uint64_t)rng;
        rng = mix64(rng);
        b = b * ((__int128)((rng % 100000) + 1)) + (__int128)((rng >> 32) % 977);
        if (a == 0) a = 1;
        if (b == 0) b = 1;
        mpz_t za, zb;
        mpz_init2(za, 256);
        mpz_init2(zb, 256);
        mpz_set_i128(za, a);
        mpz_set_i128(zb, b);
        int f2 = hil2_i128(a, b);
        int g2 = hil2_mpz(za, zb);
        int f7 = hil7_i128(a, b);
        int g7 = hil7_mpz(za, zb);
        bool ok = (f2 == g2) && (f7 == g7);
        mpz_clear(za);
        mpz_clear(zb);
        if (!ok) return false;
    }

    // (2) Hilbert reciprocity: for positive a, b built from primes
    // {2,3,5,11,13,17,23,29,41,43}, prod_{p | 2ab} (a,b)_p == +1 (c_inf = +1).
    {
        static const uint64_t prs[10] = {2, 3, 5, 11, 13, 17, 23, 29, 41, 43};
        for (int tr = 0; tr < 60; ++tr) {
            mpz_t a, b;
            mpz_init2(a, 256);
            mpz_init2(b, 256);
            mpz_set_ui(a, 1);
            mpz_set_ui(b, 1);
            bool used[10] = {};
            for (int i = 0; i < 10; ++i) {
                rng = mix64(rng);
                int ea = (int)(rng % 4);
                rng = mix64(rng);
                int eb = (int)(rng % 4);
                for (int e = 0; e < ea; ++e) mpz_mul_ui(a, a, (unsigned long)prs[i]);
                for (int e = 0; e < eb; ++e) mpz_mul_ui(b, b, (unsigned long)prs[i]);
                used[i] = ea > 0 || eb > 0;
            }
            int prod = 1;
            prod *= hil2_mpz(a, b);
            for (int i = 1; i < 10; ++i) {
                if (!used[i]) continue;
                prod *= hil_p_mpz(a, b, prs[i]);
                if (prod == 0) return false;
            }
            if (prod != 1) {
                mpz_clear(a);
                mpz_clear(b);
                return false;
            }
            mpz_clear(a);
            mpz_clear(b);
        }
    }

    // (3) Deterministic 7-base Miller-Rabin: exact for n < 2^64.
    static const uint64_t kPrimes[6] = {2, 3, 5, 1000003, 4294967291ULL,
                                        2305843009213693951ULL};  // 2^61 - 1
    for (int i = 0; i < 6; ++i)
        if (!is_prime_u64(kPrimes[i])) return false;
    static const uint64_t kComps[5] = {341, 561, 3215031751ULL, 4294967295ULL,
                                       3825123056546413051ULL};  // Carmichael
    for (int i = 0; i < 5; ++i)
        if (is_prime_u64(kComps[i])) return false;

    // (4) Factoring: exact distinct odd primes != 7, plus the sound skip path.
    {
        mpz_t v;
        mpz_init2(v, 512);
        // 3^2 * 5 * 7 * 101 * 1009 * 65537 * (2^61-1) -> {3,5,101,1009,65537,2^61-1}
        mpz_set_ui(v, 9);
        mpz_mul_ui(v, v, 5);
        mpz_mul_ui(v, v, 7);
        mpz_mul_ui(v, v, 101);
        mpz_mul_ui(v, v, 1009);
        mpz_mul_ui(v, v, 65537);
        mpz_mul_ui(v, v, 2305843009213693951ULL);
        OddPrimeSet ps;
        odd_primes_of_mpz(v, ps);
        if (!ps.complete || ps.n != 6) {
            mpz_clear(v);
            return false;
        }
        for (int i = 0; i < ps.n; ++i) {
            if (!is_prime_u64(ps.p[i])) {
                mpz_clear(v);
                return false;
            }
        }
        // 2^89 - 1 (prime, >= 2^64): must be SKIPPED soundly and counted.
        mpz_set_ui(v, 1);
        mpz_mul_2exp(v, v, 89);
        mpz_sub_ui(v, v, 1);
        uint64_t before = g_unfactored_large_cofactors;
        odd_primes_of_mpz(v, ps);
        bool ok = !ps.complete && g_unfactored_large_cofactors > before;
        // memo consistency: same value again gives the same result, no recount
        odd_primes_of_mpz(v, ps);
        ok = ok && (g_unfactored_large_cofactors == before + 1) && !ps.complete;
        // rho regression (2026-12-05): two semiprimes whose factors sit above
        // 2^22, so the walk passes 2^32 and the pre-mod uint64 truncation bug
        // (fixed in stage1) derailed rho: it failed on splittable composites
        // and produced a sound skip (unfactored_large_cofactors++).  Both
        // must now factor COMPLETELY with no skip:
        //   24428011349461 = 4066861 * 6006601  (45 bits; the Gate 0 witness)
        //   281475647799167 = 16777213 * 16777259 (49 bits)
        {
            const uint64_t regs[2] = {24428011349461ULL, 281475647799167ULL};
            const uint64_t want0[2] = {4066861ULL, 6006601ULL};
            const uint64_t want1[2] = {16777213ULL, 16777259ULL};
            for (int t = 0; t < 2; ++t) {
                mpz_set_ui(v, regs[t]);
                uint64_t b2 = g_unfactored_large_cofactors;
                odd_primes_of_mpz(v, ps);
                if (!ps.complete || ps.n != 2 ||
                    g_unfactored_large_cofactors != b2) {
                    mpz_clear(v);
                    return false;
                }
                const uint64_t* want = (t == 0) ? want0 : want1;
                for (int i = 0; i < 2; ++i) {
                    if (ps.p[i] != want[i] || !is_prime_u64(ps.p[i])) {
                        mpz_clear(v);
                        return false;
                    }
                }
            }
        }
        mpz_clear(v);
        if (!ok) return false;
    }

    // (5) Verdicts through the exact engine path (ParentProj::prepare_matrix):
    //     diag(1^13, 14, 14) is an integral W15 representative; congruent
    //     copies and principal sub-blocks must pass; decoys must fail.
    {
        auto run_case = [&](const int64_t* mat, int n, int rank, bool want_p27,
                            bool want_full, int want_code_full) -> bool {
            ParentProj pp;
            pp.prepare_matrix(mat, n, 15);
            if (!pp.parent_ok || pp.rP != rank) return false;
            bool ok = true;
            g_hasse_p27 = true;
            g_hasse_full = false;
            int hcode = W15_ACCEPT;
            bool got27 = w15_parent_ok(pp, &hcode);
            ok = ok && (got27 == want_p27);
            g_hasse_p27 = false;
            g_hasse_full = true;
            hcode = W15_ACCEPT;
            bool gotfull = w15_parent_ok(pp, &hcode);
            ok = ok && (gotfull == want_full);
            if (!want_full) ok = ok && (hcode == want_code_full);
            g_hasse_full = false;
            return ok;
        };
        // W = diag(1^13, 14, 14): rank-15 accept in both modes.
        {
            int64_t W[225];
            std::memset(W, 0, sizeof W);
            for (int i = 0; i < 13; ++i) W[i * 15 + i] = 1;
            W[13 * 15 + 13] = 14;
            W[14 * 15 + 14] = 14;
            if (!run_case(W, 15, 15, true, true, W15_ACCEPT)) return false;
            // principal 14-block <1^13, 14>: corank-1 accept in both modes.
            int64_t B14[196];
            std::memset(B14, 0, sizeof B14);
            for (int i = 0; i < 13; ++i) B14[i * 14 + i] = 1;
            B14[13 * 14 + 13] = 14;
            if (!run_case(B14, 14, 14, true, true, W15_ACCEPT)) return false;
            // principal 13-block <1^13>: corank-2 accept in both modes.
            int64_t B13[169];
            std::memset(B13, 0, sizeof B13);
            for (int i = 0; i < 13; ++i) B13[i * 13 + i] = 1;
            if (!run_case(B13, 13, 13, true, true, W15_ACCEPT)) return false;
            // decoy diag(1^13, 2, 2): square det, but c_2 = +1 -> P2 kill.
            int64_t D1[225];
            std::memset(D1, 0, sizeof D1);
            for (int i = 0; i < 13; ++i) D1[i * 15 + i] = 1;
            D1[13 * 15 + 13] = 2;
            D1[14 * 15 + 14] = 2;
            if (!run_case(D1, 15, 15, false, false, W15_KILL_P2)) return false;
            // decoy diag(1^13, 231, 231): det = 231^2 (square), and the class
            // is c_p = (231, -1)_p = -1 exactly at {2, 3, 7, 11} (even
            // cardinality, Hilbert reciprocity). p27 ACCEPTS (c_2 = c_7 = -1
            // and 3, 11 unchecked); full KILLS at p = 3.
            int64_t D2[225];
            std::memset(D2, 0, sizeof D2);
            for (int i = 0; i < 13; ++i) D2[i * 15 + i] = 1;
            D2[13 * 15 + 13] = 231;
            D2[14 * 15 + 14] = 231;
            if (!run_case(D2, 15, 15, true, false, W15_KILL_ODD)) return false;
            // decoy <1^13, 231> at rank 14: (231,-1)_2 = (231,-1)_7 = -1 so p27
            // passes; full kills at p = 3 ((231,-1)_3 = -1 != +1).
            int64_t D3[196];
            std::memset(D3, 0, sizeof D3);
            for (int i = 0; i < 13; ++i) D3[i * 14 + i] = 1;
            D3[13 * 14 + 13] = 231;
            if (!run_case(D3, 14, 14, true, false, W15_KILL_ODD)) return false;
            // decoy diag(1^13, 3, 147) at rank 15: square det, c_2 = -1, but
            // c_7 = +1 -> P7 kill in both modes.
            int64_t D6[225];
            std::memset(D6, 0, sizeof D6);
            for (int i = 0; i < 13; ++i) D6[i * 15 + i] = 1;
            D6[13 * 15 + 13] = 3;
            D6[14 * 15 + 14] = 147;
            if (!run_case(D6, 15, 15, false, false, W15_KILL_P7)) return false;
            // decoy <1^13, 2> at rank 14: c_2(B)(2,-1)_2 = +1 != -1 -> P2.
            int64_t D4[196];
            std::memset(D4, 0, sizeof D4);
            for (int i = 0; i < 13; ++i) D4[i * 14 + i] = 1;
            D4[13 * 14 + 13] = 2;
            if (!run_case(D4, 14, 14, false, false, W15_KILL_P2)) return false;
            // decoy rank 15 with non-square det: SQ kill before any signs.
            int64_t D5[225];
            std::memset(D5, 0, sizeof D5);
            for (int i = 0; i < 14; ++i) D5[i * 15 + i] = 1;
            D5[14 * 15 + 14] = 2;
            if (!run_case(D5, 15, 15, false, false, W15_KILL_SQ)) return false;
        }
    }

    // (6) i128 view vs mpz-only view of the same minors: identical verdicts
    //     (strictly diagonally dominant => PD, so prepare succeeds with the
    //     greedy pivot minors; both engine views must agree in both modes).
    {
        for (int tr = 0; tr < 30; ++tr) {
            int64_t mat[196];
            rng = mix64(rng);
            int64_t d0 = (int64_t)(rng % 50) + 100;
            for (int i = 0; i < 14; ++i)
                for (int j = 0; j < 14; ++j) mat[i * 14 + j] = 0;
            for (int i = 0; i < 14; ++i) mat[i * 14 + i] = d0 + i;
            for (int i = 0; i < 14; ++i)
                for (int j = i + 1; j < 14; ++j) {
                    rng = mix64(rng);
                    mat[i * 14 + j] = mat[j * 14 + i] = (int64_t)(rng % 9) - 4;
                }
            ParentProj pp;
            pp.prepare_matrix(mat, 14, 14);
            if (!pp.parent_ok || pp.rP < 13) continue;
            mpz_t zm[16];
            for (int k = 0; k < 16; ++k) mpz_init2(zm[k], 512);
            // view 1: exactly as the engine loads it (i128 or GMP path)
            HW.begin(pp.rP);
            w15_load_parent(pp);
            g_hasse_p27 = true;
            g_hasse_full = false;
            int v1 = w15_verdict();
            g_hasse_p27 = false;
            g_hasse_full = true;
            int v1f = w15_verdict();
            // view 2: force the mpz-only view of the same minors
            HW.begin(pp.rP);
            for (int k = 1; k <= pp.rP; ++k) {
                if (pp.use_i128) {
                    mpz_set_i128(zm[k], pp.minors128[k - 1]);
                    HW.setz(k, zm[k]);
                } else {
                    HW.setz(k, pp.minors[k - 1]);
                }
            }
            g_hasse_p27 = true;
            g_hasse_full = false;
            int v2 = w15_verdict();
            g_hasse_p27 = false;
            g_hasse_full = true;
            int v2f = w15_verdict();
            g_hasse_full = false;
            for (int k = 0; k < 16; ++k) mpz_clear(zm[k]);
            if (v1 != v2 || v1f != v2f) return false;
        }
    }

    // (7) Sylvester pair algebra: for a random SPD 7x7 integer matrix with
    //     parent = rows/cols 0..4, x = 5, mx = 6 (exact Bareiss determinants):
    //       det5 == D (the parent Bareiss det), dx == det(M|_{0..5}),
    //       dmx == det(M|_{0..4,6}), and (dx*dmx - beta^2)/D == det(M|_{0..6})
    //       with beta = D*M[5][6] - c_mx^T adj(M|_{0..4}) c_x (exact i128).
    {
        for (int tr = 0; tr < 20; ++tr) {
            int64_t A[7][7];
            for (int i = 0; i < 7; ++i)
                for (int j = 0; j < 7; ++j) {
                    rng = mix64(rng);
                    A[i][j] = (int64_t)(rng % 5) - 2;
                }
            int64_t M[7][7];
            for (int i = 0; i < 7; ++i)
                for (int j = 0; j < 7; ++j) {
                    int64_t sk = 0;
                    for (int k = 0; k < 7; ++k) sk += A[k][i] * A[k][j];
                    M[i][j] = sk;
                }
            int64_t flat[49];
            for (int i = 0; i < 5; ++i)
                for (int j = 0; j < 5; ++j) flat[i * 5 + j] = M[i][j];
            ParentProj pp;
            pp.prepare_matrix(flat, 5, 5);
            if (!pp.parent_ok || pp.rP != 5 || !pp.use_i128) continue;
            auto det_of = [&](int nr, const int* cols) -> __int128 {
                int64_t sub[49];
                for (int i = 0; i < nr; ++i)
                    for (int j = 0; j < nr; ++j) sub[i * nr + j] = M[cols[i]][cols[j]];
                int rk = 0;
                if (!GB->psd_rank(sub, nr, nr, &rk) || rk != nr) return -2;
                if (!mpz_fits_slong_p(GB->A[nr - 1][nr - 1])) return -2;
                return (__int128)mpz_get_si(GB->A[nr - 1][nr - 1]);
            };
            int c5[5] = {0, 1, 2, 3, 4};
            int c5x[6] = {0, 1, 2, 3, 4, 5};
            int c5m[6] = {0, 1, 2, 3, 4, 6};
            int c7[7] = {0, 1, 2, 3, 4, 5, 6};
            __int128 D = pp.D128;
            __int128 d5 = det_of(5, c5);
            __int128 dx = det_of(6, c5x);
            __int128 dmx = det_of(6, c5m);
            __int128 d7 = det_of(7, c7);
            if (d5 == -2 || dx == -2 || dmx == -2 || d7 == -2) continue;
            if (d5 != D) return false;
            int64_t cx[5], cmx[5];
            for (int i = 0; i < 5; ++i) {
                cx[i] = M[i][5];
                cmx[i] = M[i][6];
            }
            __int128 quad = 0;
            for (int i = 0; i < 5; ++i) {
                __int128 acc = 0;
                for (int j = 0; j < 5; ++j) acc += pp.adj128[i][j] * (__int128)cx[j];
                quad += (__int128)cmx[i] * acc;
            }
            __int128 beta = D * (__int128)M[5][6] - quad;
            if (bitlen_i128(dx) > 61 || bitlen_i128(dmx) > 61 ||
                bitlen_i128(beta) > 61 || bitlen_i128(D) > 61)
                continue;
            __int128 num = dx * dmx - beta * beta;
            if (num % D != 0) return false;
            if (num / D != d7) return false;
        }
    }

    return true;
}

static bool selftest_r5() {
    const bool s27 = g_hasse_p27;
    const bool sf = g_hasse_full;
    bool ok = selftest_r5_impl();
    g_hasse_p27 = s27;
    g_hasse_full = sf;
    return ok;
}

static bool selftest_r4() {
    if (!selftest()) return false;
    // M_sS exact perfect-square arithmetic: is_exact_sq_u128 must agree with
    // GMP mpz_perfect_square_p on squares, on k^2+1, and on the Note 82 4.1
    // law shape det = 2^18 * 7^(15-b_S) * u^2 (b_S odd => exact square;
    // the same shape with b_S even must be rejected).
    for (uint64_t k = 1; k <= 300; ++k) {
        unsigned __int128 sq = (unsigned __int128)k * k;
        if (!is_exact_sq_u128(sq)) return false;
        GSYL->set_i128(GSYL->z_dx, (__int128)sq);
        if (!mpz_perfect_square_p(GSYL->z_dx)) return false;
        if (k >= 2) {
            if (is_exact_sq_u128(sq + 1u)) return false;
            GSYL->set_i128(GSYL->z_dx, (__int128)(sq + 1u));
            if (mpz_perfect_square_p(GSYL->z_dx)) return false;
        }
        for (int bs = 1; bs <= 13; bs += 2) {
            unsigned __int128 det = (unsigned __int128)1 << 18;
            for (int e = 0; e < 15 - bs; ++e) det *= 7u;
            det *= (unsigned __int128)k * k;
            if (!is_exact_sq_u128(det)) return false;
            GSYL->set_i128(GSYL->z_dx, (__int128)det);
            if (!mpz_perfect_square_p(GSYL->z_dx)) return false;
            det *= 7u;  // b_S even: violates the law shape, must be rejected
            if (is_exact_sq_u128(det)) return false;
            GSYL->set_i128(GSYL->z_dx, (__int128)det);
            if (mpz_perfect_square_p(GSYL->z_dx)) return false;
        }
    }
    const int lams[] = {14, 28, 21, 105, 36, 45, 54, 135};
    for (int lam : lams) {
        for (uint64_t k = 1; k <= 200; ++k) {
            unsigned __int128 sq = (unsigned __int128)k * k;
            unsigned __int128 scaled = sq * (unsigned __int128)lam;
            if (!is_prime_to_lam_sq_u128_fast(scaled, lam)) return false;
            GSYL->set_i128(GSYL->z_dx, (__int128)scaled);
            if (!GSYL->is_prime_to_lam_sq_mpz(GSYL->z_dx, lam)) return false;
            if (k >= 2 && (k % 2 != 0) && (k % 3 != 0) && (k % 5 != 0) && (k % 7 != 0)) {
                if (is_prime_to_lam_sq_u128_fast(scaled * 11u, lam)) return false;
                GSYL->set_i128(GSYL->z_dx, (__int128)(scaled * 11u));
                if (GSYL->is_prime_to_lam_sq_mpz(GSYL->z_dx, lam)) return false;
            }
        }
        unsigned __int128 big = ((unsigned __int128)1u << 40) + 1234567u;
        unsigned __int128 big_sq = big * big;
        if (!is_prime_to_lam_sq_u128_fast(big_sq * (unsigned __int128)lam, lam)) return false;
        if (is_prime_to_lam_sq_u128_fast((big_sq + 1u) * (unsigned __int128)lam, lam)) return false;
    }
    return true;
}

#ifndef ENGINE2_V5_NO_MAIN
int main(int argc, char** argv) {
    string controls, file, mode_s = "D1", order_s = "d1";
    int max_depth = -1;
    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        auto need = [&](const char* f) {
            (void)f;
            if (i + 1 >= argc) std::exit(2);
            return string(argv[++i]);
        };
        if (a == "--controls") controls = need("--controls");
        else if (a == "--mode") mode_s = need("--mode");
        else if (a == "--order") order_s = need("--order");
        else if (a == "--max-depth") max_depth = std::stoi(need("--max-depth"));
        else if (a == "--node-cap") g_node_cap = std::stoll(need("--node-cap"));
        else if (a == "--corank0-sq") g_use_corank0_sq = true;
        else if (a == "--no-corank0-sq") g_use_corank0_sq = false;
        else if (a == "--msS-exact-sq") g_use_msS_exact_sq = true;
        else if (a == "--hasse-w15-p27") g_hasse_p27 = true;
        else if (a == "--hasse-w15-full") g_hasse_full = true;
        else if (a == "--no-w15-corank2") g_w15_corank2 = false;
        else if (a == "--mate-sylv-d1") g_mate_sylv_mode = 2;
        else if (a == "--mate-sylv-pure") g_mate_sylv_mode = 1;
        else if (a == "--mate-sylv-off") g_mate_sylv_mode = 0;
        else if (a == "--sylv-kneser-only") g_sylv_all_strata = false;
        else if (a == "--no-carry-mate") g_carry_mate = false;
        else if (a == "--no-lazy-rsrq") g_lazy_rsrq = false;
        else if (a == "--inline-zker") g_inline_zker = true;
        else if (a == "--no-inline-zker") g_inline_zker = false;
        else if (a == "--max-d2") g_max_d2_visits = std::stoll(need("--max-d2"));
        else if (a == "--progress-every") g_progress_every = std::stoull(need("--progress-every"));
        else if (a == "--verify-r13") g_verify_r13 = true;
        else if (a == "--no-r11-rref") g_use_r11_rref = false;
        else if (!a.empty() && a[0] != '-') file = a;
        else { std::fprintf(stderr, "unknown %s\n", a.c_str()); return 2; }
    }
    GB = new Bareiss();
    GSYL = new SylScratch();
    for (int t = 0; t < 4; ++t) GPROJ[t] = new ParentProj();
    auto release_globals = []() {
        for (int t = 0; t < 4; ++t) { delete GPROJ[t]; GPROJ[t] = nullptr; }
        delete GB;
        GB = nullptr;
        delete GSYL;
        GSYL = nullptr;
    };
    if (!selftest_r4()) {
        std::fprintf(stderr, "selftest_r4 FAIL\n");
        release_globals();
        return 1;
    }
    if (!selftest_r5()) {
        std::fprintf(stderr, "selftest_r5 FAIL\n");
        release_globals();
        return 1;
    }
    gstat = Stats{};
    g_killed_hasse_p2 = g_killed_hasse_p7 = g_killed_hasse_odd = 0;
    g_killed_hasse_sq = g_unfactored_large_cofactors = 0;
    g_hasse_parent_kills = g_hasse_child_kills = g_hasse_pair_kills = 0;
    g_hasse_block_kills = g_hasse_checks = 0;

    if (!controls.empty()) {
        int rc = run_controls(controls);
        auto ctoks = tokenize(controls);
        size_t cp = 0;
        int frame_checked = 0;
        while (cp < ctoks.size() && ctoks[cp] != "END") {
            if (ctoks[cp] == "CONTROLS") { cp += 2; continue; }
            string cname = ctoks[cp + 1], ckind = ctoks[cp + 2];
            int cexp = std::stoi(ctoks[cp + 3]);
            cp += 4;
            if (ckind == "FRAME") {
                int cm = std::stoi(ctoks[cp]);
                string cms = ctoks[cp + 1];
                int callow = std::stoi(ctoks[cp + 2]);
                cp += 3;
                int cn = std::stoi(ctoks[cp++]);
                vector<int> idxs(cn), Qd(cn * cn), Sd(cn * cn);
                for (int i = 0; i < cn; ++i) idxs[i] = std::stoi(ctoks[cp++]);
                for (int i = 0; i < cn * cn; ++i) Qd[i] = std::stoi(ctoks[cp++]);
                for (int i = 0; i < cn * cn; ++i) Sd[i] = std::stoi(ctoks[cp++]);
                if (cexp != 0) {
                    auto chk = [&]<int MM>() {
                        const auto& gm = geom<MM>();
                        constexpr int O = Geom<MM>::ORB;
                        vector<int8_t> Qv((size_t)O * O, 0), Sv((size_t)O * O, 0);
                        for (int a = 0; a < cn; ++a)
                            for (int b = 0; b < cn; ++b) {
                                Qv[(size_t)idxs[a] * O + idxs[b]] = (int8_t)Qd[a * cn + b];
                                Sv[(size_t)idxs[a] * O + idxs[b]] = (int8_t)Sd[a * cn + b];
                            }
                        if (!cd08_block_r4<MM>(gm, idxs.data(), cn, Qv.data(), Sv.data(), true)) {
                            std::fprintf(stderr, "cd08_block_r4 rejected positive control %s!\n", cname.c_str());
                            std::exit(1);
                        }
                        ++frame_checked;
                    };
                    (void)cms; (void)callow;
                    if (cm == 2) chk.template operator()<2>();
                    else if (cm == 7) chk.template operator()<7>();
                    else if (cm == 11) chk.template operator()<11>();
                }
            } else if (ckind == "RAWPSD") {
                cp += 1; int cn = std::stoi(ctoks[cp++]); cp += (size_t)cn * cn;
            } else if (ckind == "RAWR13" || ckind == "RAWMOD49" || ckind == "RAWMOD343") {
                int cn = std::stoi(ctoks[cp++]); cp += (size_t)cn * cn;
            } else if (ckind == "RULE") {
                cp += 2; int cn = std::stoi(ctoks[cp++]); cp += (size_t)cn + (size_t)cn * cn;
            }
        }
        std::printf("POSITIVE_FRAMES_CD08_R4_PASS %d\n", frame_checked);
        release_globals();
        return rc;
    }

    SearchMode mode = MODE_D1;
    if (mode_s == "I") mode = MODE_I;
    else if (mode_s == "II") mode = MODE_II;
    else if (mode_s == "III") mode = MODE_III;
    const auto& g = geom<7>();
    auto toks = tokenize(file);
    size_t p = 0;
    while (p < toks.size() && toks[p] != "ROOTS") ++p;
    ++p;
    auto t0 = std::chrono::steady_clock::now();
    int nroots = 0;
    uint64_t sum_nodes = 0, sum_surv = 0;
    while (p < toks.size()) {
        int n = std::stoi(toks[p++]);
        if (p + (size_t)n + 1 >= toks.size()) break;
        vector<int> orbits(n);
        for (int i = 0; i < n; ++i) orbits[i] = std::stoi(toks[p++]);
        int nord = std::stoi(toks[p++]);
        vector<int> ord(nord);
        for (int i = 0; i < nord; ++i) ord[i] = std::stoi(toks[p++]);
        vector<int> Q(n * n), S(n * n);
        for (int i = 0; i < n * n; ++i) Q[i] = std::stoi(toks[p++]);
        for (int i = 0; i < n * n; ++i) S[i] = std::stoi(toks[p++]);

        State<7> st;
        st.gm = &g;
        st.load_dense(orbits.data(), n, Q.data(), S.data());
        HierInfo hier = compute_hier(st, mode);
        RootOut out;
        g_nodes_total = 0;
        g_d2_visits = 0;
        if (order_s == "d1" && st.n == 12) dfs_d1_r4(st, mode, hier, max_depth, out);
        else dfs_fixed_r4(st, ord.data(), nord, 0, max_depth, mode, hier, out);
        emit_root(nroots++, out);
        sum_nodes += out.nodes;
        sum_surv += out.surv;
    }
    long long ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
    std::printf("TOTAL %d %llu %llu | TIME_S %lld.%03lld | killed_corank0_sq=%llu killed_mate_sylv=%llu killed_msS_exact_sq=%llu bareiss_parents=%llu skipped_rsrq=%llu carried_d3=%llu raw=%llu killed_hasse_p2=%llu killed_hasse_p7=%llu killed_hasse_odd=%llu killed_hasse_sq=%llu unfactored_large_cofactors=%llu hasse_parent_kills=%llu hasse_child_kills=%llu hasse_pair_kills=%llu hasse_block_kills=%llu hasse_checks=%llu w15_r13_kill_verdicts=%llu\n",
                nroots, (unsigned long long)sum_nodes, (unsigned long long)sum_surv,
                ms / 1000, ms % 1000,
                (unsigned long long)g_killed_corank0_sq,
                (unsigned long long)g_killed_mate_sylv,
                (unsigned long long)g_killed_msS_exact_sq,
                (unsigned long long)gstat.bareiss_parents,
                (unsigned long long)g_skipped_rsrq_prep,
                (unsigned long long)g_carried_d3_nodes,
                (unsigned long long)gstat.raw,
                (unsigned long long)g_killed_hasse_p2,
                (unsigned long long)g_killed_hasse_p7,
                (unsigned long long)g_killed_hasse_odd,
                (unsigned long long)g_killed_hasse_sq,
                (unsigned long long)g_unfactored_large_cofactors,
                (unsigned long long)g_hasse_parent_kills,
                (unsigned long long)g_hasse_child_kills,
                (unsigned long long)g_hasse_pair_kills,
                (unsigned long long)g_hasse_block_kills,
                (unsigned long long)g_hasse_checks,
                (unsigned long long)g_w15_r13_kill_verdicts);
    release_globals();
    return 0;
}
#endif  // ENGINE2_V5_NO_MAIN
