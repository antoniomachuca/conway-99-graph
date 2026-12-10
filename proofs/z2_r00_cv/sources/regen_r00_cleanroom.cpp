// Clean-room Criterion 3 R_0 Catalog Regenerator
// Derived strictly from formal Lean definitions:
//   - Conway/Z2Quotient.lean (QuotientSystem)
//   - Conway/Z2CD08.lean (MsS, MrS, MsQ, MrQ PSD + rank bounds)
//   - Conway/Z2BlockUnion3.lean (no_block_union3_sys / bu3)
//
// Zero floating-point arithmetic. All PSD/rank checks use exact integer
// fraction-free symmetric Bareiss elimination (__int128 with exact 256-bit
// overflow-free fallback and rem == 0 divisibility assertions).

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using i128 = __int128_t;
using u128 = __uint128_t;

// ============================================================================
// Exact 256-bit helper for overflow-free Bareiss: (a * b - c * d) / prev
// ============================================================================

struct U256 {
    uint64_t w[4]; // little-endian limbs
};

static inline U256 u256_zero() { return {{0, 0, 0, 0}}; }

static inline bool u256_is_zero(const U256 &a) {
    return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0;
}

static inline int u256_cmp(const U256 &a, const U256 &b) {
    for (int i = 3; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

static inline U256 u256_add(const U256 &a, const U256 &b) {
    U256 r = u256_zero();
    u128 carry = 0;
    for (int i = 0; i < 4; ++i) {
        u128 s = (u128)a.w[i] + b.w[i] + carry;
        r.w[i] = (uint64_t)s;
        carry = s >> 64;
    }
    assert(carry == 0);
    return r;
}

static inline U256 u256_sub(const U256 &a, const U256 &b) {
    // Assumes a >= b
    U256 r = u256_zero();
    u128 borrow = 0;
    for (int i = 0; i < 4; ++i) {
        u128 ai = a.w[i];
        u128 bi = (u128)b.w[i] + borrow;
        if (ai >= bi) {
            r.w[i] = (uint64_t)(ai - bi);
            borrow = 0;
        } else {
            r.w[i] = (uint64_t)((((u128)1 << 64) + ai) - bi);
            borrow = 1;
        }
    }
    assert(borrow == 0);
    return r;
}

static inline U256 mul_u128_to_u256(u128 x, u128 y) {
    uint64_t x0 = (uint64_t)x;
    uint64_t x1 = (uint64_t)(x >> 64);
    uint64_t y0 = (uint64_t)y;
    uint64_t y1 = (uint64_t)(y >> 64);

    u128 p00 = (u128)x0 * y0;
    u128 p01 = (u128)x0 * y1;
    u128 p10 = (u128)x1 * y0;
    u128 p11 = (u128)x1 * y1;

    U256 r = u256_zero();
    r.w[0] = (uint64_t)p00;

    u128 c1 = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    r.w[1] = (uint64_t)c1;

    u128 c2 = (c1 >> 64) + (p01 >> 64) + (p10 >> 64) + (uint64_t)p11;
    r.w[2] = (uint64_t)c2;

    u128 c3 = (c2 >> 64) + (p11 >> 64);
    r.w[3] = (uint64_t)c3;
    assert((c3 >> 64) == 0);
    return r;
}

static inline void divmod_u256_u128(const U256 &num, u128 den, U256 &quot, u128 &rem) {
    assert(den > 0);
    // den must fit in signed i128 (< 2^127) so 2*rem + bit never overflows u128.
    assert((den >> 127) == 0);
    quot = u256_zero();
    rem = 0;

    int top_limb = 3;
    while (top_limb >= 0 && num.w[top_limb] == 0) --top_limb;
    if (top_limb < 0) return;

    for (int limb = top_limb; limb >= 0; --limb) {
        uint64_t v = num.w[limb];
        for (int bit = 63; bit >= 0; --bit) {
            rem = (rem << 1) | ((v >> bit) & 1ULL);
            if (rem >= den) {
                rem -= den;
                quot.w[limb] |= (1ULL << bit);
            }
        }
    }
}

static uint64_t g_bareiss_256_fallbacks = 0;
static u128 g_bareiss_max_abs_minor = 0;

static inline u128 abs_i128(i128 x) {
    if (x >= 0) return (u128)x;
    return (u128)(-(x + 1)) + 1;
}

static i128 mul_sub_div256(i128 a, i128 b, i128 c, i128 d, i128 prev) {
    assert(prev > 0);
    ++g_bareiss_256_fallbacks;

    bool neg1 = (a < 0) ^ (b < 0);
    U256 u1 = mul_u128_to_u256(abs_i128(a), abs_i128(b));
    if (u256_is_zero(u1)) neg1 = false;

    bool neg2 = (c < 0) ^ (d < 0);
    U256 u2 = mul_u128_to_u256(abs_i128(c), abs_i128(d));
    if (u256_is_zero(u2)) neg2 = false;

    // We want term1 - term2 = term1 + (-term2)
    bool neg2_flipped = !neg2;
    if (u256_is_zero(u2)) neg2_flipped = false;

    bool neg_res = false;
    U256 mag = u256_zero();
    if (neg1 == neg2_flipped) {
        mag = u256_add(u1, u2);
        neg_res = neg1;
    } else {
        int cmp = u256_cmp(u1, u2);
        if (cmp == 0) {
            return 0;
        } else if (cmp > 0) {
            mag = u256_sub(u1, u2);
            neg_res = neg1;
        } else {
            mag = u256_sub(u2, u1);
            neg_res = neg2_flipped;
        }
    }

    U256 quot;
    u128 rem;
    divmod_u256_u128(mag, (u128)prev, quot, rem);
    assert(rem == 0);
    assert(quot.w[2] == 0 && quot.w[3] == 0);
    assert((quot.w[1] >> 63) == 0); // fits strictly in signed i128

    u128 qmag = ((u128)quot.w[1] << 64) | (u128)quot.w[0];
    if (qmag > g_bareiss_max_abs_minor) g_bareiss_max_abs_minor = qmag;
    return neg_res ? -(i128)qmag : (i128)qmag;
}

static inline i128 bareiss_step(i128 a, i128 b, i128 c, i128 d, i128 prev) {
    constexpr u128 SAFE_LIM = ((u128)1 << 62);
    u128 aa = abs_i128(a), bb = abs_i128(b), cc = abs_i128(c), dd = abs_i128(d);
    if (aa < SAFE_LIM && bb < SAFE_LIM && cc < SAFE_LIM && dd < SAFE_LIM) {
        i128 num = a * b - c * d;
        i128 rem = num % prev;
        assert(rem == 0);
        i128 q = num / prev;
        u128 aq = abs_i128(q);
        if (aq > g_bareiss_max_abs_minor) g_bareiss_max_abs_minor = aq;
        return q;
    }
    return mul_sub_div256(a, b, c, d, prev);
}

static std::string u128_to_str(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(char('0' + (int)(v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

// ============================================================================
// Exact symmetric fraction-free Bareiss PSD + rank test
// ============================================================================

// Returns true iff symmetric n x n integer matrix M is PSD, and sets out_rank.
static bool is_psd_and_rank(i128 M[12][12], int n, int &out_rank) {
    i128 prev = 1;
    for (int k = 0; k < n; ++k) {
        int piv = -1;
        for (int i = k; i < n; ++i) {
            if (M[i][i] < 0) return false;
            if (M[i][i] > 0 && piv == -1) piv = i;
        }
        if (piv == -1) {
            // All remaining diagonal entries are 0 -> PSD iff remaining submatrix is 0.
            for (int i = k; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if (M[i][j] != 0) return false;
                }
            }
            out_rank = k;
            return true;
        }
        if (piv != k) {
            for (int j = k; j < n; ++j) std::swap(M[k][j], M[piv][j]);
            for (int i = k; i < n; ++i) std::swap(M[i][k], M[i][piv]);
        }
        i128 d = M[k][k];
        assert(d > 0);
        for (int i = k + 1; i < n; ++i) {
            for (int j = i; j < n; ++j) {
                i128 v = bareiss_step(d, M[i][j], M[i][k], M[k][j], prev);
                M[i][j] = v;
                M[j][i] = v;
            }
        }
        prev = d;
    }
    out_rank = n;
    return true;
}

// ============================================================================
// Line-0 Geometry & Constraints (Conway/Z2Quotient.lean, Z2CD08.lean, Z2BlockUnion3.lean)
// ============================================================================

static int g_MQ[12][12];
static int g_G[12][12];

static void init_line0_geometry() {
    // 6 bases c in 0..5 -> edges (0, c+1)
    // orbit 2c:   g[0]=+1, g[c+1]=+1; E[0]=1, E[c+1]=1
    // orbit 2c+1: g[0]=+1, g[c+1]=-1; E[0]=1, E[c+1]=1
    int E[7][12] = {};
    int gv[7][12] = {};
    for (int c = 0; c < 6; ++c) {
        E[0][2 * c] = 1;
        E[c + 1][2 * c] = 1;
        E[0][2 * c + 1] = 1;
        E[c + 1][2 * c + 1] = 1;

        gv[0][2 * c] = 1;
        gv[c + 1][2 * c] = 1;
        gv[0][2 * c + 1] = 1;
        gv[c + 1][2 * c + 1] = -1;
    }
    for (int a = 0; a < 12; ++a) {
        for (int b = 0; b < 12; ++b) {
            int mq = 0, gg = 0;
            for (int v = 0; v < 7; ++v) {
                mq += E[v][a] * E[v][b];
                gg += gv[v][a] * gv[v][b];
            }
            g_MQ[a][b] = mq;
            g_G[a][b] = gg;
            assert(g_MQ[a][b] == ((a / 2 == b / 2) ? 2 : 1));
            int expected_g = (a == b) ? 2 : ((a == (b ^ 1)) ? 0 : 1);
            assert(g_G[a][b] == expected_g);
        }
    }
}

using Mat12 = std::array<std::array<int8_t, 12>, 12>;

// Upper-triangular packing for fast comparison / deduplication:
// 66 entries for Q, or 66 entries encoding (Q, S) pair.
using KeyQ = std::array<int8_t, 66>;
using KeyQS = std::array<int8_t, 132>;

// Check CD08 Q-matrices: sQ (rk <= 15) and rQ (rk <= 20)
static bool check_cd08_Q(const Mat12 &Q) {
    i128 M[12][12];
    int rk = 0;

    // sQ = 6*I + J - M_Q - 2*Q
    for (int a = 0; a < 12; ++a) {
        for (int b = 0; b < 12; ++b) {
            M[a][b] = (a == b ? 6 : 0) + 1 - g_MQ[a][b] - 2 * (int)Q[a][b];
        }
    }
    if (!is_psd_and_rank(M, 12, rk) || rk > 15) return false;

    // rQ = 60*I - 4*J - 3*M_Q + 15*Q
    for (int a = 0; a < 12; ++a) {
        for (int b = 0; b < 12; ++b) {
            M[a][b] = (a == b ? 60 : 0) - 4 - 3 * g_MQ[a][b] + 15 * (int)Q[a][b];
        }
    }
    if (!is_psd_and_rank(M, 12, rk) || rk > 20) return false;

    return true;
}

// Check CD08 S-matrices: sS (rk <= 15) and rS (rk <= 20)
static bool check_cd08_S(const Mat12 &S) {
    i128 M[12][12];
    int rk = 0;

    // sS = 12*I - G - 4*S
    for (int a = 0; a < 12; ++a) {
        for (int b = 0; b < 12; ++b) {
            M[a][b] = (a == b ? 12 : 0) - g_G[a][b] - 4 * (int)S[a][b];
        }
    }
    if (!is_psd_and_rank(M, 12, rk) || rk > 15) return false;

    // rS = 12*I - G + 3*S
    for (int a = 0; a < 12; ++a) {
        for (int b = 0; b < 12; ++b) {
            M[a][b] = (a == b ? 12 : 0) - g_G[a][b] + 3 * (int)S[a][b];
        }
    }
    if (!is_psd_and_rank(M, 12, rk) || rk > 20) return false;

    return true;
}

// Check exact QuotientSystem line-0 constraints + pairwise dQ >= |rS| and parity
static bool check_quotient_line0(const Mat12 &Q, const Mat12 &S) {
    for (int a = 0; a < 12; ++a) {
        if (Q[a][a] != 0 || S[a][a] != 0) return false;
        if (Q[a][a ^ 1] > 1) return false; // K = empty
        int rQ = 0, rS = 0, twos = 0;
        for (int b = 0; b < 12; ++b) {
            if (Q[a][b] != Q[b][a]) return false;
            if (S[a][b] != S[b][a]) return false;
            if (Q[a][b] < 0 || Q[a][b] > 2) return false;
            if (S[a][b] < -1 || S[a][b] > 1) return false;
            if (Q[a][b] == 1) {
                if (S[a][b] == 0) return false;
            } else {
                if (S[a][b] != 0) return false;
            }
            if (Q[a][b] == 2) ++twos;
            rQ += Q[a][b];
            rS += S[a][b];
        }
        if (rQ != 2 || rS != 0 || twos > 1) return false;
    }

    for (int a = 0; a < 12; ++a) {
        for (int b = a + 1; b < 12; ++b) {
            int dotQ = 0, dotS = 0;
            for (int w = 0; w < 12; ++w) {
                dotQ += (int)Q[a][w] * (int)Q[b][w];
                dotS += (int)S[a][w] * (int)S[b][w];
            }
            int dQ = 4 - g_MQ[a][b] - (int)Q[a][b] - dotQ;
            int rS = -g_G[a][b] - (int)S[a][b] - dotS;
            int arS = (rS >= 0) ? rS : -rS;
            if (dQ < arS) return false;
            if (((dQ - rS) & 1) != 0) return false;
        }
    }
    return true;
}

// Check Z2BlockUnion3.no_block_union3_sys (bu3):
// Returns true iff NO 3-base subset T = {c1, c2, c3} in {0..5} is closed under Q > 0 on line 0.
static bool passes_bu3(const Mat12 &Q) {
    for (int c1 = 0; c1 < 6; ++c1) {
        for (int c2 = c1 + 1; c2 < 6; ++c2) {
            for (int c3 = c2 + 1; c3 < 6; ++c3) {
                bool inT[12] = {};
                inT[2 * c1] = inT[2 * c1 + 1] = true;
                inT[2 * c2] = inT[2 * c2 + 1] = true;
                inT[2 * c3] = inT[2 * c3 + 1] = true;

                bool closed = true;
                for (int a = 0; a < 12 && closed; ++a) {
                    if (!inT[a]) continue;
                    for (int b = 0; b < 12; ++b) {
                        if (!inT[b] && Q[a][b] > 0) {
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

// Stratum classification on line 0:
//   0 = star       (has at least one Q[a][b] == 2 on line 0)
//   1 = single_arc (no Q==2 on line 0, and at least one mate edge Q[2c][2c+1] == 1)
//   2 = kneser0    (no Q==2 on line 0, and no mate edge Q[2c][2c+1] == 1)
static int classify_stratum(const Mat12 &Q) {
    bool has2 = false;
    bool hasMate1 = false;
    for (int a = 0; a < 12; ++a) {
        for (int b = a + 1; b < 12; ++b) {
            if (Q[a][b] == 2) has2 = true;
        }
    }
    if (has2) return 0; // star
    for (int c = 0; c < 6; ++c) {
        if (Q[2 * c][2 * c + 1] == 1) hasMate1 = true;
    }
    return hasMate1 ? 1 : 2;
}

// ============================================================================
// Symmetry Group G_0 = S_6 \ltimes (Z_2)^7 and Effective G_0_eff (46,080)
// ============================================================================

static std::vector<std::array<uint8_t, 12>> g_perms_eff; // 720 * 64 = 46,080

static void init_symmetry_group() {
    g_perms_eff.reserve(46080);
    std::array<int, 6> pi = {0, 1, 2, 3, 4, 5};
    do {
        for (int mask = 0; mask < 64; ++mask) {
            std::array<uint8_t, 12> p;
            // p[new_idx] = old_idx, so M'[i][j] = M[p[i]][p[j]]
            for (int c = 0; c < 6; ++c) {
                int fc = (mask >> c) & 1;
                p[2 * c] = (uint8_t)(2 * pi[c] + fc);
                p[2 * c + 1] = (uint8_t)(2 * pi[c] + (fc ^ 1));
            }
            g_perms_eff.push_back(p);
        }
    } while (std::next_permutation(pi.begin(), pi.end()));
    assert(g_perms_eff.size() == 46080);
}

// Upper-triangular index pairs (i, j) with 0 <= i < j < 12
static int g_ut_i[66];
static int g_ut_j[66];

static void init_ut_pairs() {
    int idx = 0;
    for (int i = 0; i < 12; ++i) {
        for (int j = i + 1; j < 12; ++j) {
            g_ut_i[idx] = i;
            g_ut_j[idx] = j;
            ++idx;
        }
    }
    assert(idx == 66);
}

// Canonicalize Q under G_0_eff (46,080 elements).
// Returns lexicographically smallest upper-triangular KeyQ and exact stab size.
static KeyQ canonicalize_Q(const Mat12 &Q, int &stab_size) {
    KeyQ best;
    best.fill(127);
    stab_size = 0;

    for (const auto &p : g_perms_eff) {
        int cmp = 0;
        for (int k = 0; k < 66; ++k) {
            int8_t v = Q[p[g_ut_i[k]]][p[g_ut_j[k]]];
            if (v != best[k]) {
                cmp = (v < best[k]) ? -1 : 1;
                break;
            }
        }
        if (cmp < 0) {
            for (int k = 0; k < 66; ++k) {
                best[k] = Q[p[g_ut_i[k]]][p[g_ut_j[k]]];
            }
            stab_size = 1;
        } else if (cmp == 0) {
            ++stab_size;
        }
    }
    assert(stab_size >= 1 && (46080 % stab_size == 0));
    return best;
}

// Canonicalize (Q, S) under G_0_eff (46,080 elements).
// Returns lexicographically smallest KeyQS (first 66 = Q, next 66 = S) and exact stab size.
static KeyQS canonicalize_QS(const Mat12 &Q, const Mat12 &S, int &stab_size) {
    KeyQS best;
    best.fill(127);
    stab_size = 0;

    for (const auto &p : g_perms_eff) {
        int cmp = 0;
        for (int k = 0; k < 66; ++k) {
            int8_t v = Q[p[g_ut_i[k]]][p[g_ut_j[k]]];
            if (v != best[k]) {
                cmp = (v < best[k]) ? -1 : 1;
                break;
            }
        }
        if (cmp == 0) {
            for (int k = 0; k < 66; ++k) {
                int8_t v = S[p[g_ut_i[k]]][p[g_ut_j[k]]];
                if (v != best[66 + k]) {
                    cmp = (v < best[66 + k]) ? -1 : 1;
                    break;
                }
            }
        }
        if (cmp < 0) {
            for (int k = 0; k < 66; ++k) {
                best[k] = Q[p[g_ut_i[k]]][p[g_ut_j[k]]];
                best[66 + k] = S[p[g_ut_i[k]]][p[g_ut_j[k]]];
            }
            stab_size = 1;
        } else if (cmp == 0) {
            ++stab_size;
        }
    }
    assert(stab_size >= 1 && (46080 % stab_size == 0));
    return best;
}

// Explicit full G_0 = S_6 \ltimes (Z_2)^7 (92,160 elements) verification on a single (Q, S)
// Directly computes (-1)^{fl[0]} e_0 +- (-1)^{fl[c+1]} e_{pi(c)+1} gauge signs eta[a] = (-1)^{fl[0]}.
static KeyQS canonicalize_QS_full92160(const Mat12 &Q, const Mat12 &S, int &stab_size) {
    KeyQS best;
    best.fill(127);
    stab_size = 0;

    std::array<int, 6> pi = {0, 1, 2, 3, 4, 5};
    do {
        for (int fl = 0; fl < 128; ++fl) {
            int fl0 = fl & 1;
            int eta = fl0 ? -1 : 1;
            // Forward map: old orbit 2c+s -> new orbit 2*pi[c] + (s ^ fl0 ^ fl[c+1])
            uint8_t invp[12];
            int8_t eta_arr[12];
            for (int c = 0; c < 6; ++c) {
                int flc = (fl >> (c + 1)) & 1;
                int sw = fl0 ^ flc;
                for (int s = 0; s < 2; ++s) {
                    int old_o = 2 * c + s;
                    int new_o = 2 * pi[c] + (s ^ sw);
                    invp[new_o] = (uint8_t)old_o;
                    eta_arr[new_o] = (int8_t)eta;
                }
            }
            int cmp = 0;
            for (int k = 0; k < 66; ++k) {
                int i = g_ut_i[k], j = g_ut_j[k];
                int8_t v = Q[invp[i]][invp[j]];
                if (v != best[k]) {
                    cmp = (v < best[k]) ? -1 : 1;
                    break;
                }
            }
            if (cmp == 0) {
                for (int k = 0; k < 66; ++k) {
                    int i = g_ut_i[k], j = g_ut_j[k];
                    int8_t v = (int8_t)((int)eta_arr[i] * (int)eta_arr[j] * (int)S[invp[i]][invp[j]]);
                    if (v != best[66 + k]) {
                        cmp = (v < best[66 + k]) ? -1 : 1;
                        break;
                    }
                }
            }
            if (cmp < 0) {
                for (int k = 0; k < 66; ++k) {
                    int i = g_ut_i[k], j = g_ut_j[k];
                    best[k] = Q[invp[i]][invp[j]];
                    best[66 + k] = (int8_t)((int)eta_arr[i] * (int)eta_arr[j] * (int)S[invp[i]][invp[j]]);
                }
                stab_size = 1;
            } else if (cmp == 0) {
                ++stab_size;
            }
        }
    } while (std::next_permutation(pi.begin(), pi.end()));
    assert(stab_size >= 2 && (92160 % stab_size == 0));
    return best;
}

static Mat12 unpack_Q(const KeyQ &kq) {
    Mat12 Q;
    for (int i = 0; i < 12; ++i) Q[i].fill(0);
    for (int k = 0; k < 66; ++k) {
        Q[g_ut_i[k]][g_ut_j[k]] = kq[k];
        Q[g_ut_j[k]][g_ut_i[k]] = kq[k];
    }
    return Q;
}

static void unpack_QS(const KeyQS &kqs, Mat12 &Q, Mat12 &S) {
    for (int i = 0; i < 12; ++i) {
        Q[i].fill(0);
        S[i].fill(0);
    }
    for (int k = 0; k < 66; ++k) {
        int i = g_ut_i[k], j = g_ut_j[k];
        Q[i][j] = Q[j][i] = kqs[k];
        S[i][j] = S[j][i] = kqs[66 + k];
    }
}

// ============================================================================
// Exact analytical count of all labelled Q graphs on {0..11} (K = empty, even cycles)
// ============================================================================

static uint64_t analytical_labelled_Q_count() {
    // c[m] = number of partitions of 2m labelled vertices into Q=2 pairs and Q=1 even cycles (>= 4)
    uint64_t fact[13];
    fact[0] = 1;
    for (int i = 1; i <= 12; ++i) fact[i] = fact[i - 1] * (uint64_t)i;

    uint64_t c[7] = {};
    c[0] = 1;
    for (int m = 1; m <= 6; ++m) {
        int n = 2 * m;
        // L = 2 (Q=2 pair containing vertex 0)
        uint64_t total = (uint64_t)(n - 1) * c[m - 1];
        // L = 4, 6, ..., n (undirected even cycle containing vertex 0)
        for (int L = 4; L <= n; L += 2) {
            // C(n-1, L-1) * (L-1)! / 2 = (n-1)! / (2 * (n-L)!)
            uint64_t ways = (fact[n - 1] / fact[n - L]) / 2ULL;
            total += ways * c[m - L / 2];
        }
        c[m] = total;
    }

    // Inclusion-exclusion over j in 0..6 bases having forbidden Q[2b][2b+1] == 2
    auto binom6 = [](int j) -> uint64_t {
        static const uint64_t b[7] = {1, 6, 15, 20, 15, 6, 1};
        return b[j];
    };
    int64_t signed_sum = 0;
    for (int j = 0; j <= 6; ++j) {
        int64_t term = (int64_t)(binom6(j) * c[6 - j]);
        if (j % 2 == 0) signed_sum += term;
        else signed_sum -= term;
    }
    assert(signed_sum > 0);
    return (uint64_t)signed_sum;
}

// ============================================================================
// Exhaustive Fresh-Base-Canonical Generator of all valid Q graphs on {0..11}
// ============================================================================

struct QEnumerator {
    Mat12 curQ;
    uint16_t used_mask = 0;
    uint64_t leaves_visited = 0;
    std::map<KeyQ, int> unique_Q; // canonical KeyQ -> exact stab size in G_0_eff

    QEnumerator() {
        for (int i = 0; i < 12; ++i) curQ[i].fill(0);
    }

    // Extend current Q=1 even cycle starting at v0, currently at prev, with length-so-far = len,
    // first neighbor = v1, and touched bases = 0..k-1.
    void extend_cycle(int v0, int v1, int prev, int len, int k) {
        // Option 1: close the cycle if len >= 4 and len is even, and v1 < prev (orientation cut)
        if (len >= 4 && (len % 2 == 0) && v1 < prev) {
            curQ[prev][v0] = curQ[v0][prev] = 1;
            start_component(k);
            curQ[prev][v0] = curQ[v0][prev] = 0;
        }
        // Option 2: add another vertex if we can still reach an even cycle
        int rem = 12 - __builtin_popcount((unsigned)used_mask);
        if (rem == 0) return;

        // Choices from already-touched bases 0..k-1
        for (int u = 0; u < 2 * k; ++u) {
            if (used_mask & (1U << u)) continue;
            used_mask |= (1U << u);
            curQ[prev][u] = curQ[u][prev] = 1;
            extend_cycle(v0, (len == 1) ? u : v1, u, len + 1, k);
            curQ[prev][u] = curQ[u][prev] = 0;
            used_mask &= ~(1U << u);
        }
        // Single canonical choice from untouched bases: u = 2*k
        if (k < 6) {
            int u = 2 * k;
            assert((used_mask & (1U << u)) == 0);
            used_mask |= (1U << u);
            curQ[prev][u] = curQ[u][prev] = 1;
            extend_cycle(v0, (len == 1) ? u : v1, u, len + 1, k + 1);
            curQ[prev][u] = curQ[u][prev] = 0;
            used_mask &= ~(1U << u);
        }
    }

    // Start next component at smallest unused vertex v0, with touched bases 0..k-1.
    void start_component(int k) {
        if (used_mask == 0xFFFU) {
            ++leaves_visited;
            int stab = 0;
            KeyQ key = canonicalize_Q(curQ, stab);
            auto it = unique_Q.find(key);
            if (it == unique_Q.end()) {
                unique_Q.emplace(key, stab);
            } else {
                assert(it->second == stab);
            }
            return;
        }

        // Smallest unused vertex
        int v0 = 0;
        while (used_mask & (1U << v0)) ++v0;
        int k_next = k;
        if (v0 / 2 >= k) {
            assert(v0 == 2 * k);
            k_next = k + 1;
        }
        used_mask |= (1U << v0);

        // Branch A: Q=2 matched pair {v0, v1} with v1/2 != v0/2 (K = empty)
        for (int u = 0; u < 2 * k_next; ++u) {
            if (used_mask & (1U << u)) continue;
            if (u / 2 == v0 / 2) continue; // K = empty forbids mate Q=2
            used_mask |= (1U << u);
            curQ[v0][u] = curQ[u][v0] = 2;
            start_component(k_next);
            curQ[v0][u] = curQ[u][v0] = 0;
            used_mask &= ~(1U << u);
        }
        if (k_next < 6) {
            int u = 2 * k_next;
            assert((used_mask & (1U << u)) == 0);
            used_mask |= (1U << u);
            curQ[v0][u] = curQ[u][v0] = 2;
            start_component(k_next + 1);
            curQ[v0][u] = curQ[u][v0] = 0;
            used_mask &= ~(1U << u);
        }

        // Branch B: Q=1 even cycle starting at v0 (need at least 3 more unused vertices)
        int rem = 12 - __builtin_popcount((unsigned)used_mask);
        if (rem >= 3) {
            extend_cycle(v0, -1, v0, 1, k_next);
        }

        used_mask &= ~(1U << v0);
    }
};

// ============================================================================
// Self-tests for arithmetic, Bareiss PSD+rank, and G_0 symmetry
// ============================================================================

static void run_self_tests() {
    // 1. Test 256-bit arithmetic against exact known values (both <= 2^62 and > 2^62)
    {
        i128 a = (i128)1000000000000000000LL; // 10^18
        i128 b = (i128)9000000000000000000LL; // 9 * 10^18
        i128 c = (i128)-3000000000000000000LL;
        i128 d = (i128)2000000000000000000LL;
        // a*b - c*d = 9*10^36 - (-6*10^36) = 15*10^36
        i128 prev = (i128)3000000000000000000LL; // 3 * 10^18
        i128 q = mul_sub_div256(a, b, c, d, prev);
        assert(q == (i128)5000000000000000000LL);
        // Test > 2^64 inputs (overflows i128 product!)
        i128 big1 = ((i128)1 << 70) + 7;
        i128 big2 = ((i128)1 << 68) + 3;
        i128 q2 = mul_sub_div256(big1, big2, big1, 3, big1);
        assert(q2 == ((i128)1 << 68));
        // Reset fallback counter after unit test
        g_bareiss_256_fallbacks = 0;
        g_bareiss_max_abs_minor = 0;
    }

    // 2. Test Bareiss PSD + rank controls
    {
        i128 M[12][12];
        int rk = -1;

        // Identity -> PSD, rank 12
        for (int i = 0; i < 12; ++i)
            for (int j = 0; j < 12; ++j) M[i][j] = (i == j) ? 1 : 0;
        assert(is_psd_and_rank(M, 12, rk) && rk == 12);

        // Zero -> PSD, rank 0
        for (int i = 0; i < 12; ++i)
            for (int j = 0; j < 12; ++j) M[i][j] = 0;
        assert(is_psd_and_rank(M, 12, rk) && rk == 0);

        // Zero diag with nonzero off-diag -> NOT PSD
        M[3][7] = M[7][3] = 1;
        assert(!is_psd_and_rank(M, 12, rk));

        // Singular PSD with leading zeros: rank 5
        for (int i = 0; i < 12; ++i)
            for (int j = 0; j < 12; ++j) M[i][j] = 0;
        int vecs[5][12] = {
            {0, 0, 1, 2, 0, -1, 0, 0, 3, 0, 0, 1},
            {0, 0, 0, 1, 1, 0, 2, 0, 0, -1, 0, 0},
            {0, 0, 0, 0, 0, 2, -1, 1, 0, 0, 1, 0},
            {0, 0, 0, 0, 0, 0, 0, 3, 1, 1, 0, -2},
            {0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -3, 1},
        };
        for (int i = 0; i < 12; ++i)
            for (int j = 0; j < 12; ++j)
                for (int r = 0; r < 5; ++r)
                    M[i][j] += (i128)vecs[r][i] * vecs[r][j];
        assert(is_psd_and_rank(M, 12, rk) && rk == 5);

        // Positive diagonal, negative Schur complement -> NOT PSD
        for (int i = 0; i < 12; ++i)
            for (int j = 0; j < 12; ++j) M[i][j] = (i == j) ? 2 : 0;
        M[0][1] = M[1][0] = 3; // det = 4 - 9 = -5 < 0
        assert(!is_psd_and_rank(M, 12, rk));

        g_bareiss_256_fallbacks = 0;
        g_bareiss_max_abs_minor = 0;
    }
}

// ============================================================================
// Bijective 1-to-1 Verification Against data/r00_all_2848.txt
// ============================================================================

static const char *stratum_name(int s) {
    if (s == 0) return "star";
    if (s == 1) return "single_arc";
    return "kneser0";
}

static bool verify_against_catalog(const std::string &path,
                                   const std::map<KeyQS, int> &regen_surviving) {
    std::ifstream fin(path);
    if (!fin) {
        std::fprintf(stderr, "ERROR: cannot open catalog file '%s'\n", path.c_str());
        return false;
    }

    std::string line;
    auto next_line = [&]() -> bool {
        if (!std::getline(fin, line)) return false;
        if (!line.empty() && line.back() == '\r') line.pop_back();
        return true;
    };

    if (!next_line() || line != "R0ALL2848") {
        std::fprintf(stderr, "ERROR: unexpected header line 1: '%s'\n", line.c_str());
        return false;
    }
    int n_declared = 0;
    if (!next_line() || std::sscanf(line.c_str(), "N %d", &n_declared) != 1) {
        std::fprintf(stderr, "ERROR: unexpected header line 2: '%s'\n", line.c_str());
        return false;
    }
    if (!next_line() || line.rfind("ORDER ", 0) != 0) {
        std::fprintf(stderr, "ERROR: unexpected header line 3: '%s'\n", line.c_str());
        return false;
    }
    if (!next_line() || line != "ROOTS") {
        std::fprintf(stderr, "ERROR: unexpected header line 4: '%s'\n", line.c_str());
        return false;
    }

    std::set<KeyQS> file_keys;
    int file_count = 0;
    int file_dups = 0;
    int file_invalid = 0;
    int file_stratum_mismatch = 0;
    uint64_t file_strata[3] = {0, 0, 0};
    uint64_t file_labelled_sum = 0;

    while (next_line()) {
        if (line.empty()) continue;
        assert(line[0] == '#');

        // Parse stratum=... from comment header
        std::string hdr_stratum;
        {
            size_t pos = line.find("stratum=");
            assert(pos != std::string::npos);
            pos += 8;
            size_t end = line.find_first_of(" \t", pos);
            hdr_stratum = (end == std::string::npos) ? line.substr(pos) : line.substr(pos, end - pos);
        }

        // Read 12 and 0..11
        int n_on = 0;
        assert(next_line() && std::sscanf(line.c_str(), "%d", &n_on) == 1 && n_on == 12);
        assert(next_line());
        {
            std::istringstream iss(line);
            for (int i = 0; i < 12; ++i) {
                int v = -1;
                assert((iss >> v) && v == i);
            }
        }

        // Read 30 and 12..41
        int n_off = 0;
        assert(next_line() && std::sscanf(line.c_str(), "%d", &n_off) == 1 && n_off == 30);
        assert(next_line());
        {
            std::istringstream iss(line);
            for (int i = 0; i < 30; ++i) {
                int v = -1;
                assert((iss >> v) && v == 12 + i);
            }
        }

        Mat12 Q, S;
        for (int r = 0; r < 12; ++r) {
            assert(next_line());
            std::istringstream iss(line);
            for (int c = 0; c < 12; ++c) {
                int v = 99;
                assert(iss >> v);
                Q[r][c] = (int8_t)v;
            }
        }
        for (int r = 0; r < 12; ++r) {
            assert(next_line());
            std::istringstream iss(line);
            for (int c = 0; c < 12; ++c) {
                int v = 99;
                assert(iss >> v);
                S[r][c] = (int8_t)v;
            }
        }

        ++file_count;

        // Independently verify all constraints on the loaded block
        bool ok = check_quotient_line0(Q, S) && check_cd08_Q(Q) && check_cd08_S(S) && passes_bu3(Q);
        if (!ok) ++file_invalid;

        int st = classify_stratum(Q);
        ++file_strata[st];
        if (hdr_stratum != stratum_name(st)) {
            ++file_stratum_mismatch;
        }

        int stab = 0;
        KeyQS key = canonicalize_QS(Q, S, stab);
        if (!file_keys.insert(key).second) {
            ++file_dups;
        } else {
            file_labelled_sum += 46080ULL / (uint64_t)stab;
        }
    }

    size_t matched = 0;
    size_t missing_from_file = 0;
    size_t extra_in_file = 0;

    for (const auto &kv : regen_surviving) {
        if (file_keys.count(kv.first)) ++matched;
        else ++missing_from_file;
    }
    for (const auto &k : file_keys) {
        if (!regen_surviving.count(k)) ++extra_in_file;
    }

    std::printf("\n[Step 4] Bijective 1-to-1 Verification Against '%s':\n", path.c_str());
    std::printf("  Declared N in file               : %d\n", n_declared);
    std::printf("  Blocks parsed from file          : %d\n", file_count);
    std::printf("  File blocks failing constraints  : %d\n", file_invalid);
    std::printf("  File duplicate canonical classes : %d\n", file_dups);
    std::printf("  File stratum header mismatches   : %d\n", file_stratum_mismatch);
    std::printf("  File strata (star/1arc/k0)       : (%llu, %llu, %llu)\n",
                (unsigned long long)file_strata[0],
                (unsigned long long)file_strata[1],
                (unsigned long long)file_strata[2]);
    std::printf("  File Orbit-Stabilizer labelled   : %llu\n", (unsigned long long)file_labelled_sum);
    std::printf("  Exact canonical set intersection : %zu / %zu\n", matched, regen_surviving.size());
    std::printf("  Missing from file (in regen only): %zu\n", missing_from_file);
    std::printf("  Extra in file (not in regen)     : %zu\n", extra_in_file);

    bool exact_bijection =
        (file_count == n_declared) &&
        (file_invalid == 0) &&
        (file_dups == 0) &&
        (file_stratum_mismatch == 0) &&
        (matched == regen_surviving.size()) &&
        (matched == file_keys.size()) &&
        (missing_from_file == 0) &&
        (extra_in_file == 0) &&
        (file_strata[0] == 1089 && file_strata[1] == 1178 && file_strata[2] == 581);

    std::printf("  BIJECTIVE VERDICT                : %s\n",
                exact_bijection ? "PASS (EXACT 1-TO-1 BIJECTION, 2848/2848)" : "FAIL");
    return exact_bijection;
}

// ============================================================================
// Main Regeneration Pipeline
// ============================================================================

int main(int argc, char **argv) {
    std::string catalog_path = "data/r00_all_2848.txt";
    if (argc >= 2) catalog_path = argv[1];

    auto t0 = std::chrono::steady_clock::now();

    init_line0_geometry();
    init_ut_pairs();
    init_symmetry_group();
    run_self_tests();

    std::printf("=== Clean-Room Criterion 3 R_0 Catalog Regenerator ===\n");
    std::printf("Geometry: line 0 (12 orbits, 6 bases), K = empty, |G_0| = 92160, |G_0_eff| = 46080\n");

    // Step 1: Enumerate ALL valid Q graphs (K=empty, row sum 2, even Q=1 cycles) up to G_0_eff
    QEnumerator qenum;
    qenum.start_component(0);

    uint64_t expected_Q_labelled = analytical_labelled_Q_count();
    uint64_t observed_Q_labelled = 0;
    for (const auto &kv : qenum.unique_Q) {
        observed_Q_labelled += 46080ULL / (uint64_t)kv.second;
    }

    std::printf("\n[Step 1] Exhaustive Q Enumeration (before pairwise/CD08):\n");
    std::printf("  Search leaves visited            : %llu\n", (unsigned long long)qenum.leaves_visited);
    std::printf("  Unique canonical Q classes       : %zu\n", qenum.unique_Q.size());
    std::printf("  Orbit-Stabilizer labelled Q sum  : %llu\n", (unsigned long long)observed_Q_labelled);
    std::printf("  Analytical inclusion-excl count  : %llu\n", (unsigned long long)expected_Q_labelled);
    assert(observed_Q_labelled == expected_Q_labelled);
    std::printf("  EXHAUSTIVENESS PROOF             : EXACT MATCH (0 missing labelled Q)\n");

    // Step 2: Filter Q by exact CD08 (sQ, rQ) and enumerate all alternating S assignments
    size_t q_pass_cd08 = 0;
    uint64_t qs_total_tried = 0;
    uint64_t qs_fail_pairwise = 0;
    uint64_t qs_fail_cd08_S = 0;
    std::map<KeyQS, int> valid_before_bu3; // KeyQS -> exact stab size in G_0_eff

    for (const auto &kv : qenum.unique_Q) {
        Mat12 Q = unpack_Q(kv.first);
        if (!check_cd08_Q(Q)) continue;
        ++q_pass_cd08;

        // Decompose Q=1 subgraph into even cycles
        bool vis[12] = {};
        std::vector<std::vector<int>> cycles;
        for (int start = 0; start < 12; ++start) {
            if (vis[start]) continue;
            int deg1 = 0;
            for (int u = 0; u < 12; ++u) {
                if (Q[start][u] == 1) ++deg1;
            }
            if (deg1 == 0) {
                vis[start] = true;
                continue;
            }
            assert(deg1 == 2);
            std::vector<int> cyc;
            int cur = start, prev = -1;
            while (true) {
                vis[cur] = true;
                cyc.push_back(cur);
                int nxt = -1;
                for (int u = 0; u < 12; ++u) {
                    if (Q[cur][u] == 1 && u != prev) {
                        nxt = u;
                        break;
                    }
                }
                assert(nxt != -1);
                if (nxt == start) break;
                prev = cur;
                cur = nxt;
            }
            assert(cyc.size() >= 4 && (cyc.size() % 2 == 0));
            cycles.push_back(cyc);
        }
        assert(cycles.size() <= 3);

        int num_sign_choices = 1 << (int)cycles.size();
        for (int smask = 0; smask < num_sign_choices; ++smask) {
            ++qs_total_tried;
            Mat12 S;
            for (int i = 0; i < 12; ++i) S[i].fill(0);
            for (size_t ci = 0; ci < cycles.size(); ++ci) {
                int8_t sgn = ((smask >> ci) & 1) ? -1 : 1;
                const auto &cyc = cycles[ci];
                for (size_t idx = 0; idx < cyc.size(); ++idx) {
                    int u = cyc[idx];
                    int v = cyc[(idx + 1) % cyc.size()];
                    S[u][v] = S[v][u] = sgn;
                    sgn = (int8_t)(-sgn);
                }
            }

            if (!check_quotient_line0(Q, S)) {
                ++qs_fail_pairwise;
                continue;
            }
            if (!check_cd08_S(S)) {
                ++qs_fail_cd08_S;
                continue;
            }

            int stab = 0;
            KeyQS kqs = canonicalize_QS(Q, S, stab);
            auto it = valid_before_bu3.find(kqs);
            if (it == valid_before_bu3.end()) {
                valid_before_bu3.emplace(kqs, stab);
            } else {
                assert(it->second == stab);
            }
        }
    }

    // Step 3: Cross-check G_0 (92,160) vs G_0_eff (46,080) on first 20 surviving blocks
    {
        int checked = 0;
        for (const auto &kv : valid_before_bu3) {
            Mat12 Q, S;
            unpack_QS(kv.first, Q, S);
            int stab92 = 0;
            KeyQS k92 = canonicalize_QS_full92160(Q, S, stab92);
            assert(k92 == kv.first);
            assert(stab92 == 2 * kv.second);
            if (++checked >= 20) break;
        }
        std::printf("\n[Step 2] Symmetry Group Cross-Check (92,160 vs 46,080):\n");
        std::printf("  Verified %d blocks: identical canonical keys, exact stab92 == 2 * stab46080.\n", checked);
    }

    // Step 4: Apply bu3 and compute exact counts & Orbit-Stabilizer labelled sums
    uint64_t labelled_before_bu3 = 0;
    uint64_t classes_killed_bu3 = 0, labelled_killed_bu3 = 0;
    uint64_t classes_after_bu3 = 0, labelled_after_bu3 = 0;
    uint64_t strata_after[3] = {0, 0, 0};
    uint64_t strata_before[3] = {0, 0, 0};
    std::map<KeyQS, int> regen_surviving;

    for (const auto &kv : valid_before_bu3) {
        Mat12 Q, S;
        unpack_QS(kv.first, Q, S);
        uint64_t orb_size = 46080ULL / (uint64_t)kv.second;
        labelled_before_bu3 += orb_size;
        int st = classify_stratum(Q);
        ++strata_before[st];

        if (passes_bu3(Q)) {
            ++classes_after_bu3;
            labelled_after_bu3 += orb_size;
            ++strata_after[st];
            regen_surviving.emplace(kv.first, kv.second);
        } else {
            ++classes_killed_bu3;
            labelled_killed_bu3 += orb_size;
        }
    }

    std::printf("\n[Step 3] Exact Clean-Room Regeneration Summary:\n");
    std::printf("  Q classes passing CD08 (sQ, rQ)  : %zu\n", q_pass_cd08);
    std::printf("  Alternating (Q,S) tried          : %llu\n", (unsigned long long)qs_total_tried);
    std::printf("    failed line-0 / pairwise       : %llu\n", (unsigned long long)qs_fail_pairwise);
    std::printf("    failed CD08 (sS, rS)           : %llu\n", (unsigned long long)qs_fail_cd08_S);
    std::printf("  Valid (Q,S) BEFORE bu3           : %zu classes  (labelled = %llu)\n",
                valid_before_bu3.size(), (unsigned long long)labelled_before_bu3);
    std::printf("    strata BEFORE bu3 (star/1arc/k0): (%llu, %llu, %llu)\n",
                (unsigned long long)strata_before[0],
                (unsigned long long)strata_before[1],
                (unsigned long long)strata_before[2]);
    std::printf("  Killed by bu3                    : %llu classes  (labelled = %llu)\n",
                (unsigned long long)classes_killed_bu3,
                (unsigned long long)labelled_killed_bu3);
    std::printf("  Surviving bu3 (R_0 catalog)      : %llu classes  (labelled = %llu)\n",
                (unsigned long long)classes_after_bu3,
                (unsigned long long)labelled_after_bu3);
    std::printf("    strata AFTER bu3 (star/1arc/k0): (%llu, %llu, %llu)\n",
                (unsigned long long)strata_after[0],
                (unsigned long long)strata_after[1],
                (unsigned long long)strata_after[2]);

    bool verified = verify_against_catalog(catalog_path, regen_surviving);

    auto t1 = std::chrono::steady_clock::now();
    int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();

    std::printf("\n[Runtime & Arithmetic Audit]\n");
    std::printf("  Bareiss max |minor| observed     : %s\n", u128_to_str(g_bareiss_max_abs_minor).c_str());
    std::printf("  Bareiss 256-bit fallbacks used   : %llu\n", (unsigned long long)g_bareiss_256_fallbacks);
    std::printf("  Floating-point operations        : 0\n");
    std::printf("  Elapsed wall time                : %lld.%03lld s\n",
                (long long)(elapsed_ms / 1000), (long long)(elapsed_ms % 1000));

    return verified ? 0 : 1;
}
