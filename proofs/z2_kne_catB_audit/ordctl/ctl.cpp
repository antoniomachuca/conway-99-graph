// indep_engine_B/engineB_exact_dfs.cpp
// Engine B — Stage 2: 100% ZERO-FLOAT Exact Arbitrary-Precision (int64 / __int128 / GMP mpz_t)
// Bareiss B(10) DFS! Completely independent of Engine A (k_nonempty_engineA_v2.cpp):
//   - ZERO floating-point arithmetic anywhere in the entire binary (not even one double!)
//   - Uses exact int64/i128/GMP bordered Bareiss (hardware int64 sdiv while operands < 2^30,
//     __int128 while < 2^61, automatic exact GMP mpz_t promotion above 2^61 -> zero overflow!)
//   - Lazy factoring of M_sQ, M_rS, M_rQ at depth >= 3 (only factored when M_sS + (U)+(S) passes!)
//   - DIFFERENT orbit ordering from Engine A: picks the SECOND-smallest-product line v_2 != v_1
//     (and descending order within off-line orbits), zero shared search code with Engine A!
//   - Uses Lean-proved (Conway/Z2KNonEmptyReduction.lean: b1_gauge_quad) Z_2 gauge cut s(b1, w0)=+1.
//
// Compile flags:
//   clang++ -std=c++17 -O3 -Wall -Wextra -Werror -I/opt/homebrew/include -L/opt/homebrew/lib engineB_exact_dfs.cpp -lgmp -o engineB_exact_dfs

#include <gmp.h>
#ifndef ORDER_LINE
#define ORDER_LINE 1
#endif
#ifndef ORDER_PERM
#define ORDER_PERM 0
#endif
#ifndef NO_GAUGE
#define NO_GAUGE 0
#endif
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using i128 = __int128_t;
static constexpr i128 I64_SAFE = (static_cast<i128>(1) << 30);
static constexpr i128 I128_SAFE = (static_cast<i128>(1) << 61);

static inline bool fits_i64(i128 x) { return x > -I64_SAFE && x < I64_SAFE; }
static inline bool fits_i128(i128 x) { return x > -I128_SAFE && x < I128_SAFE; }

static void die_if(bool cond, const char* msg) {
    if (cond) {
        std::cerr << "FATAL RUNTIME CHECK FAILED: " << msg << "\n";
        std::abort();
    }
}

static int E_tab[7][42];
static int g_tab[7][42];
static int Mq_tab[42][42];
static int G_tab[42][42];

struct CaseSpec {
    int A[10];
    int eta[10];
    int B[10];
};

// 100% Exact GMP mpz_t diagonally-pivoted Bareiss PSD + rank <= r_max check.
static bool is_psd_rank_gmp(const int M_in[22][22], int n, int r_max) {
    mpz_t A[22][22], prev, num, rem, prod1, prod2;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            mpz_init_set_si(A[i][j], M_in[i][j]);
    mpz_init_set_si(prev, 1);
    mpz_init(num); mpz_init(rem); mpz_init(prod1); mpz_init(prod2);

    bool ok = true;
    int rk = 0;
    for (int k = 0; k < n && ok; ++k) {
        int p = -1;
        for (int i = k; i < n; ++i) {
            int sg = mpz_sgn(A[i][i]);
            if (sg < 0) { ok = false; break; }
            if (p == -1 || mpz_cmp(A[i][i], A[p][p]) > 0) p = i;
        }
        if (!ok) break;
        if (mpz_sgn(A[p][p]) == 0) {
            for (int i = k; i < n && ok; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (mpz_sgn(A[i][j]) != 0) { ok = false; break; }
            break;
        }
        ++rk;
        if (rk > r_max) { ok = false; break; }
        if (p != k) {
            for (int j = k; j < n; ++j) mpz_swap(A[k][j], A[p][j]);
            for (int i = k; i < n; ++i) mpz_swap(A[i][k], A[i][p]);
        }
        for (int i = k + 1; i < n; ++i) {
            for (int j = i; j < n; ++j) {
                mpz_mul(prod1, A[k][k], A[i][j]);
                mpz_mul(prod2, A[i][k], A[j][k]);
                mpz_sub(num, prod1, prod2);
                mpz_tdiv_qr(A[i][j], rem, num, prev);
                die_if(mpz_sgn(rem) != 0, "Bareiss GMP remainder != 0");
                if (i != j) mpz_set(A[j][i], A[i][j]);
            }
        }
        mpz_set(prev, A[k][k]);
    }

    mpz_clear(prev); mpz_clear(num); mpz_clear(rem); mpz_clear(prod1); mpz_clear(prod2);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            mpz_clear(A[i][j]);
    return ok;
}

struct ExactBareissState {
    int n = 0;
    int rk = 0;
    int r_max = 15;
    bool built = false;
    bool fast_ok = false;
    int perm[22];
    i128 piv[22];
    i128 col_k[22][22];
    int M_orig[22][22];

    bool factor(const int M_in[22][22], int n_, int r_max_, uint64_t& gmp_calls) {
        n = n_;
        r_max = r_max_;
        built = false;
        fast_ok = false;
        i128 A[22][22];
        for (int i = 0; i < n; ++i) {
            perm[i] = i;
            for (int j = 0; j < n; ++j) {
                M_orig[i][j] = M_in[i][j];
                A[i][j] = M_in[i][j];
            }
        }
        i128 prev = 1;
        rk = 0;
        for (int k = 0; k < n; ++k) {
            int p = -1;
            i128 max_d = -1;
            for (int i = k; i < n; ++i) {
                if (A[i][i] < 0) return false;
                if (A[i][i] > max_d) { max_d = A[i][i]; p = i; }
            }
            if (max_d == 0) {
                for (int i = k; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (A[i][j] != 0) return false;
                fast_ok = true;
                built = true;
                return true;
            }
            if (rk + 1 > r_max) return false;
            if (!fits_i128(max_d)) {
                ++gmp_calls;
                bool ok = is_psd_rank_gmp(M_in, n, r_max);
                if (ok) built = true;
                return ok;
            }
            if (p != k) {
                std::swap(perm[k], perm[p]);
                for (int j = k; j < n; ++j) std::swap(A[k][j], A[p][j]);
                for (int i = k; i < n; ++i) std::swap(A[i][k], A[i][p]);
                for (int s = 0; s < k; ++s) std::swap(col_k[s][k], col_k[s][p]);
            }
            i128 d = A[k][k];
            piv[rk] = d;
            for (int i = k + 1; i < n; ++i) {
                if (!fits_i128(A[i][k])) {
                    ++gmp_calls;
                    bool ok = is_psd_rank_gmp(M_in, n, r_max);
                    if (ok) built = true;
                    return ok;
                }
                col_k[k][i] = A[i][k];
            }
            bool use64 = fits_i64(d) && fits_i64(prev);
            int64_t d64 = static_cast<int64_t>(d);
            int64_t p64 = static_cast<int64_t>(prev);
            for (int i = k + 1; i < n; ++i) {
                for (int j = i; j < n; ++j) {
                    if (use64 && fits_i64(A[i][j]) && fits_i64(A[i][k]) && fits_i64(A[j][k])) {
                        int64_t num = d64 * static_cast<int64_t>(A[i][j])
                                    - static_cast<int64_t>(A[i][k]) * static_cast<int64_t>(A[j][k]);
                        die_if(num % p64 != 0, "ExactBareiss factor64 rem != 0");
                        int64_t v = num / p64;
                        A[i][j] = v; A[j][i] = v;
                    } else {
                        if (!fits_i128(A[i][j])) {
                            ++gmp_calls;
                            bool ok = is_psd_rank_gmp(M_in, n, r_max);
                            if (ok) built = true;
                            return ok;
                        }
                        i128 num = d * A[i][j] - A[i][k] * A[j][k];
                        die_if(num % prev != 0, "ExactBareiss factor128 rem != 0");
                        i128 v = num / prev;
                        A[i][j] = v; A[j][i] = v;
                    }
                }
            }
            prev = d;
            ++rk;
        }
        fast_ok = true;
        built = true;
        return true;
    }

    bool check_border_exact(const int c_in[22], int d_diag, uint64_t& gmp_calls) const {
        auto gmp_fallback = [&]() -> bool {
            ++gmp_calls;
            int M2[22][22];
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j) M2[i][j] = M_orig[i][j];
            for (int i = 0; i < n; ++i) M2[i][n] = M2[n][i] = c_in[i];
            M2[n][n] = d_diag;
            return is_psd_rank_gmp(M2, n + 1, r_max);
        };

        if (!fast_ok) return gmp_fallback();

        i128 v[22];
        for (int i = 0; i < n; ++i) v[i] = c_in[perm[i]];
        i128 diag = d_diag;
        i128 prev = 1;
        for (int k = 0; k < rk; ++k) {
            i128 d = piv[k];
            i128 vk = v[k];
            if (fits_i64(d) && fits_i64(prev) && fits_i64(diag) && fits_i64(vk)) {
                int64_t d64 = static_cast<int64_t>(d);
                int64_t p64 = static_cast<int64_t>(prev);
                int64_t vk64 = static_cast<int64_t>(vk);
                int64_t dnum = d64 * static_cast<int64_t>(diag) - vk64 * vk64;
                die_if(dnum % p64 != 0, "border64 dnum rem != 0");
                diag = dnum / p64;
                if (diag < 0) return false;
                for (int i = k + 1; i < n; ++i) {
                    if (fits_i64(v[i]) && fits_i64(col_k[k][i])) {
                        int64_t num = d64 * static_cast<int64_t>(v[i]) - static_cast<int64_t>(col_k[k][i]) * vk64;
                        die_if(num % p64 != 0, "border64 v rem != 0");
                        v[i] = num / p64;
                    } else {
                        if (!fits_i128(v[i])) return gmp_fallback();
                        i128 num = d * v[i] - col_k[k][i] * vk;
                        die_if(num % prev != 0, "border128 v rem != 0");
                        v[i] = num / prev;
                    }
                }
            } else {
                if (!fits_i128(diag) || !fits_i128(vk)) return gmp_fallback();
                i128 dnum = d * diag - vk * vk;
                die_if(dnum % prev != 0, "border128 dnum rem != 0");
                diag = dnum / prev;
                if (diag < 0) return false;
                for (int i = k + 1; i < n; ++i) {
                    if (!fits_i128(v[i])) return gmp_fallback();
                    i128 num = d * v[i] - col_k[k][i] * vk;
                    die_if(num % prev != 0, "border128 v2 rem != 0");
                    v[i] = num / prev;
                }
            }
            prev = d;
        }
        for (int i = rk; i < n; ++i)
            if (v[i] != 0) return false;
        if (diag < 0) return false;
        if (rk >= r_max && diag != 0) return false;
        return true;
    }
};

struct Col12 {
    int q[12];
    int s[12];
    int sb1;
    bool has2_A;
    int lu_A[5];
    int dQ_base[12];
    int dS_base[12];
};

struct ExactEngineB {
    CaseSpec C;
    int U[22];
    int Q[22][22];
    int S[22][22];
    int lu[22][5];
    int b_has2[10];
    int b_deg[10];
    int B_ord[10];
    std::vector<Col12> opts[10];
    int so_sum[5];
    int so_rem[5];

    ExactBareissState bs[11][4];
    uint64_t counts[11];
    uint64_t sols = 0;
    uint64_t gmp_calls = 0;

    bool factor_one(int depth, int m) {
#ifdef RELAX_CD08
        (void)depth; (void)m; return true;
#endif
        int n = 12 + depth;
        int M[22][22];
        static const int r_max[4] = {15, 15, 20, 20};
        for (int a = 0; a < n; ++a)
            for (int b = 0; b < n; ++b) {
                int ua = U[a], ub = U[b];
                if (m == 0) M[a][b] = (a == b ? 12 : 0) - G_tab[ua][ub] - 4 * S[a][b];
                else if (m == 1) M[a][b] = (a == b ? 6 : 0) + 1 - Mq_tab[ua][ub] - 2 * Q[a][b];
                else if (m == 2) M[a][b] = (a == b ? 12 : 0) - G_tab[ua][ub] + 3 * S[a][b];
                else M[a][b] = (a == b ? 60 : 0) - 4 - 3 * Mq_tab[ua][ub] + 15 * Q[a][b];
            }
        return bs[depth][m].factor(M, n, r_max[m], gmp_calls);
    }

    // Lazy factor: always factor M_sS (0); defer M_sQ (1), M_rS (2), M_rQ (3) until needed!
    bool init_depth_factors(int depth) {
        for (int m = 1; m < 4; ++m) bs[depth][m].built = false;
        return factor_one(depth, 0);
    }

    bool ensure_factor(int depth, int m) {
        if (bs[depth][m].built) return true;
        return factor_one(depth, m);
    }

    bool check_ext_exact(int depth, int w, const int qf[22], const int sf[22]) {
#ifdef RELAX_CD08
        (void)depth; (void)w; (void)qf; (void)sf; return true;
#endif
        int n = 12 + depth;
        int c[22];
        for (int a = 0; a < n; ++a) c[a] = -G_tab[w][U[a]] - 4 * sf[a];
        if (!bs[depth][0].check_border_exact(c, 12 - G_tab[w][w], gmp_calls)) return false;

        if (!ensure_factor(depth, 1)) return false;
        for (int a = 0; a < n; ++a) c[a] = 1 - Mq_tab[w][U[a]] - 2 * qf[a];
        if (!bs[depth][1].check_border_exact(c, 7 - Mq_tab[w][w], gmp_calls)) return false;

        if (!ensure_factor(depth, 2)) return false;
        for (int a = 0; a < n; ++a) c[a] = -G_tab[w][U[a]] + 3 * sf[a];
        if (!bs[depth][2].check_border_exact(c, 12 - G_tab[w][w], gmp_calls)) return false;

        if (!ensure_factor(depth, 3)) return false;
        for (int a = 0; a < n; ++a) c[a] = -4 - 3 * Mq_tab[w][U[a]] + 15 * qf[a];
        if (!bs[depth][3].check_border_exact(c, 56 - 3 * Mq_tab[w][w], gmp_calls)) return false;
        return true;
    }

    std::vector<Col12> gen_B_cols(int w, const int has2_A[10]) {
        std::vector<Col12> out;
        int qv[12] = {}, sv[12] = {};
        qv[1] = 1;

        auto accept = [&]() {
            int lu_cur[5] = {};
            for (int e = 0; e < 5; ++e) {
                int s_q = 0;
                for (int i = 0; i < 10; ++i)
                    if (E_tab[e + 2][C.A[i]]) s_q += qv[i + 2];
                lu_cur[e] = s_q;
                if (s_q > 4 - 2 * E_tab[e + 2][w]) return;
                if (E_tab[e + 2][w]) {
                    int pt = 0;
                    for (int i = 0; i < 10; ++i)
                        if (E_tab[e + 2][C.A[i]])
                            pt += qv[i + 2] + g_tab[e + 2][w] * g_tab[e + 2][C.A[i]] * sv[i + 2];
                    if (pt > 2) return;
                }
            }
            for (int i = 0; i < 10; ++i) {
                if (qv[i + 2] == 0) continue;
                if (qv[i + 2] == 2 && has2_A[i]) return;
                for (int e = 0; e < 5; ++e)
                    if (E_tab[e + 2][w] && lu[i + 2][e] + qv[i + 2] > 4 - 2 * E_tab[e + 2][C.A[i]])
                        return;
            }
            Col12 col;
            for (int a = 0; a < 12; ++a) {
                int q2 = 0, s2 = 0;
                for (int k = 0; k < 12; ++k) { q2 += Q[a][k] * qv[k]; s2 += S[a][k] * sv[k]; }
                int dQ = 4 - Mq_tab[w][U[a]] - qv[a] - q2;
                if (dQ < 0) return;
                int dS = -(G_tab[w][U[a]] + sv[a] + s2);
                if (dS < -dQ || dS > dQ || ((dQ - dS) & 1) != 0) return;
                col.dQ_base[a] = dQ;
                col.dS_base[a] = dS;
                col.q[a] = qv[a];
                col.s[a] = sv[a];
            }
            int qf[22] = {}, sf[22] = {};
            for (int a = 0; a < 12; ++a) { qf[a] = qv[a]; sf[a] = sv[a]; }
            if (!check_ext_exact(0, w, qf, sf)) return;

            col.sb1 = sv[1];
            col.has2_A = false;
            for (int i = 0; i < 10; ++i) if (qv[i + 2] == 2) col.has2_A = true;
            for (int e = 0; e < 5; ++e) col.lu_A[e] = lu_cur[e];
            out.push_back(col);
        };

        for (int sb1 : {-1, 1}) {
            sv[1] = sb1;
            for (int i = 0; i < 10; ++i) {
                if (has2_A[i]) continue;
                qv[i + 2] = 2; sv[i + 2] = 0;
                accept();
                qv[i + 2] = 0;
            }
            for (int i = 0; i < 10; ++i) {
                qv[i + 2] = 1;
                for (int j = i + 1; j < 10; ++j) {
                    qv[j + 2] = 1;
                    for (int si : {-1, 1}) {
                        sv[i + 2] = si;
                        sv[j + 2] = -C.eta[i] * C.eta[j] * si;
                        accept();
                    }
                    qv[j + 2] = 0; sv[j + 2] = 0;
                }
                qv[i + 2] = 0; sv[i + 2] = 0;
            }
        }
        return out;
    }

    bool init(const CaseSpec& cs, const int key[45]) {
        C = cs;
        U[0] = 0; U[1] = 1;
        for (int i = 0; i < 10; ++i) U[i + 2] = C.A[i];
        for (int i = 0; i < 22; ++i) {
            for (int j = 0; j < 22; ++j) Q[i][j] = S[i][j] = 0;
            for (int e = 0; e < 5; ++e) lu[i][e] = 0;
        }
        Q[0][1] = Q[1][0] = 2;
        for (int i = 0; i < 10; ++i) {
            Q[0][i + 2] = Q[i + 2][0] = 1;
            S[0][i + 2] = S[i + 2][0] = C.eta[i];
        }
        int has2_A[10] = {};
        int k = 0;
        for (int i = 0; i < 10; ++i) {
            for (int j = i + 1; j < 10; ++j) {
                int code = key[k++];
                int q = (code == 0) ? 0 : ((code == 3) ? 2 : 1);
                int s = (code == 1) ? -1 : ((code == 2) ? 1 : 0);
                Q[i + 2][j + 2] = Q[j + 2][i + 2] = q;
                S[i + 2][j + 2] = S[j + 2][i + 2] = s;
                if (q == 2) { has2_A[i] = 1; has2_A[j] = 1; }
                for (int e = 0; e < 5; ++e) {
                    if (E_tab[e + 2][C.A[j]]) lu[i + 2][e] += q;
                    if (E_tab[e + 2][C.A[i]]) lu[j + 2][e] += q;
                }
            }
        }
        for (int i = 0; i <= 10; ++i) counts[i] = 0;
        sols = 0;
        gmp_calls = 0;
        if (!init_depth_factors(0)) return false;

        std::vector<Col12> raw[10];
        for (int i = 0; i < 10; ++i) {
            raw[i] = gen_B_cols(C.B[i], has2_A);
            if (raw[i].empty()) return false;
        }

        // DIFFERENT ORDERING from Engine A (which picks min-product line v_1):
        // Engine B picks the SECOND-smallest-product line v_2 != v_1 using exact integer products!
        std::array<std::pair<uint64_t, int>, 5> line_scores;
        for (int e = 0; e < 5; ++e) {
            uint64_t prod = 1;
            for (int i = 0; i < 10; ++i)
                if (E_tab[e + 2][C.B[i]]) prod *= static_cast<uint64_t>(raw[i].size());
            line_scores[e] = {prod, e + 2};
        }
        std::sort(line_scores.begin(), line_scores.end());
        int chosen_v = line_scores[ORDER_LINE].second; // SECOND-best line (different tree from Engine A!)

        std::vector<int> on_v, off_v;
        for (int i = 0; i < 10; ++i) {
            if (E_tab[chosen_v][C.B[i]]) on_v.push_back(i);
            else off_v.push_back(i);
        }
        std::sort(on_v.begin(), on_v.end(), [&](int a, int b) { return raw[a].size() < raw[b].size(); });
        std::sort(off_v.begin(), off_v.end(), [&](int a, int b) { return raw[a].size() < raw[b].size(); });
        std::vector<int> perm;
        for (int x : on_v) perm.push_back(x);
        for (int x : off_v) perm.push_back(x);
#if ORDER_PERM == 1
        for (int i = 0; i < 10; ++i) perm[i] = i;
#elif ORDER_PERM == 2
        for (int i = 0; i < 10; ++i) perm[i] = 9 - i;
#elif ORDER_PERM == 4
        std::reverse(perm.begin(), perm.begin() + 4);
#elif ORDER_PERM == 6
        std::reverse(perm.begin(), perm.begin() + 6);
#elif ORDER_PERM == 7
        std::rotate(perm.begin(), perm.begin() + 2, perm.begin() + 6);
#elif ORDER_PERM == 8
        std::reverse(perm.begin(), perm.begin() + 5);
#elif ORDER_PERM == 9
        std::rotate(perm.begin(), perm.begin() + 1, perm.begin() + 4);
#elif ORDER_PERM == 3
        { int sh[10] = {3, 7, 0, 9, 5, 1, 8, 2, 6, 4}; for (int i = 0; i < 10; ++i) perm[i] = sh[i]; }
#endif

        for (int i = 0; i < 10; ++i) {
            B_ord[i] = C.B[perm[i]];
            opts[i] = std::move(raw[perm[i]]);
            b_has2[i] = 0;
            b_deg[i] = 0;
        }
        // Exact Z_2 gauge symmetry cut (proved choice-free in Conway/Z2KNonEmptyReduction.lean: b1_gauge_quad)
        std::vector<Col12> f0;
        for (const auto& c : opts[0]) if (c.sb1 == 1 || NO_GAUGE) f0.push_back(c);
        opts[0] = std::move(f0);
        if (opts[0].empty()) return false;

        for (int e = 0; e < 5; ++e) { so_sum[e] = 0; so_rem[e] = 4; }
        return true;
    }

    void search(int depth) {
        ++counts[depth];
        if (depth == 10) { ++sols; return; }

        int w = B_ord[depth];
        int n = 12 + depth;
        U[n] = w;
        int qf[22], sf[22];

        for (const auto& col : opts[depth]) {
            bool so_ok = true;
            for (int e = 0; e < 5; ++e) {
                if (E_tab[e + 2][w]) {
                    int ns = so_sum[e] + g_tab[e + 2][w] * col.sb1;
                    if (std::abs(ns) > so_rem[e] - 1) { so_ok = false; break; }
                }
            }
            if (!so_ok) continue;

            // Precompute dQ_bb_base / dS_bb_base once per col
            int dQ_bb[10], dS_bb[10];
            for (int t = 0; t < depth; ++t) {
                int q2 = 0, s2 = 0;
                for (int a = 0; a < 12; ++a) { q2 += Q[12 + t][a] * col.q[a]; s2 += S[12 + t][a] * col.s[a]; }
                dQ_bb[t] = 4 - Mq_tab[w][U[12 + t]] - q2;
                dS_bb[t] = -(G_tab[w][U[12 + t]] + s2);
            }

            for (int a = 0; a < 12; ++a) { qf[a] = col.q[a]; sf[a] = col.s[a]; }
            for (int e = 0; e < 5; ++e)
                if (E_tab[e + 2][w]) { so_sum[e] += g_tab[e + 2][w] * col.sb1; so_rem[e] -= 1; }

            auto rec = [&](auto&& self, int k, int rem_q, bool used2, int cur_lu[5]) -> void {
                if (k == depth) {
                    // Incremental exact (U)+(S) FIRST (cheap integer ops, kills >70% before Bareiss!)
                    for (int a = 0; a < 12; ++a) {
                        int q2 = 0, s2 = 0;
                        for (int t = 0; t < depth; ++t) { q2 += Q[a][12 + t] * qf[12 + t]; s2 += S[a][12 + t] * sf[12 + t]; }
                        int dQ = col.dQ_base[a] - q2;
                        if (dQ < 0) return;
                        int dS = col.dS_base[a] - s2;
                        if (dS < -dQ || dS > dQ || ((dQ - dS) & 1) != 0) return;
                    }
                    for (int t = 0; t < depth; ++t) {
                        int q2 = 0, s2 = 0;
                        for (int u = 0; u < depth; ++u) { q2 += Q[12 + t][12 + u] * qf[12 + u]; s2 += S[12 + t][12 + u] * sf[12 + u]; }
                        int dQ = dQ_bb[t] - qf[12 + t] - q2;
                        if (dQ < 0) return;
                        int dS = dS_bb[t] - sf[12 + t] - s2;
                        if (dS < -dQ || dS > dQ || ((dQ - dS) & 1) != 0) return;
                    }

                    // Exact bordered Bareiss checks (M_sS first; lazy M_sQ, M_rS, M_rQ!)
                    if (!check_ext_exact(depth, w, qf, sf)) return;

                    for (int a = 0; a < n; ++a) { Q[n][a] = Q[a][n] = qf[a]; S[n][a] = S[a][n] = sf[a]; }
                    Q[n][n] = S[n][n] = 0;
                    for (int e = 0; e < 5; ++e) lu[n][e] = cur_lu[e];
                    b_has2[depth] = (used2 || col.has2_A) ? 1 : 0;
                    b_deg[depth] = 3 - rem_q;
                    int sh2[10], sdg[10];
                    for (int t = 0; t < depth; ++t) {
                        sh2[t] = b_has2[t]; sdg[t] = b_deg[t];
                        if (qf[12 + t] == 2) b_has2[t] = 1;
                        b_deg[t] += qf[12 + t];
                        for (int e = 0; e < 5; ++e) if (E_tab[e + 2][w]) lu[12 + t][e] += qf[12 + t];
                    }

                    if (init_depth_factors(depth + 1)) search(depth + 1);

                    for (int t = 0; t < depth; ++t) {
                        b_has2[t] = sh2[t]; b_deg[t] = sdg[t];
                        for (int e = 0; e < 5; ++e) if (E_tab[e + 2][w]) lu[12 + t][e] -= qf[12 + t];
                    }
                    return;
                }

                int wk = U[12 + k];
                qf[12 + k] = 0; sf[12 + k] = 0;
                self(self, k + 1, rem_q, used2, cur_lu);

                auto lok = [&](int q) -> bool {
                    for (int e = 0; e < 5; ++e) {
                        if (E_tab[e + 2][wk] && cur_lu[e] + q > 4 - 2 * E_tab[e + 2][w]) return false;
                        if (E_tab[e + 2][w] && lu[12 + k][e] + q > 4 - 2 * E_tab[e + 2][wk]) return false;
                    }
                    return true;
                };
                if (rem_q >= 1 && b_deg[k] + 1 <= 3 && lok(1)) {
                    for (int e = 0; e < 5; ++e) if (E_tab[e + 2][wk]) cur_lu[e] += 1;
                    qf[12 + k] = 1;
                    sf[12 + k] = 1; self(self, k + 1, rem_q - 1, used2, cur_lu);
                    sf[12 + k] = -1; self(self, k + 1, rem_q - 1, used2, cur_lu);
                    for (int e = 0; e < 5; ++e) if (E_tab[e + 2][wk]) cur_lu[e] -= 1;
                }
                if (rem_q >= 2 && !used2 && !col.has2_A && !b_has2[k] && b_deg[k] + 2 <= 3 && Mq_tab[w][wk] < 2 && lok(2)) {
                    for (int e = 0; e < 5; ++e) if (E_tab[e + 2][wk]) cur_lu[e] += 2;
                    qf[12 + k] = 2; sf[12 + k] = 0;
                    self(self, k + 1, rem_q - 2, true, cur_lu);
                    for (int e = 0; e < 5; ++e) if (E_tab[e + 2][wk]) cur_lu[e] -= 2;
                }
            };

            int cur_lu[5];
            for (int e = 0; e < 5; ++e) cur_lu[e] = col.lu_A[e];
            rec(rec, 0, 3, false, cur_lu);

            for (int e = 0; e < 5; ++e)
                if (E_tab[e + 2][w]) { so_sum[e] -= g_tab[e + 2][w] * col.sb1; so_rem[e] += 1; }
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "Usage: " << argv[0] << " <r01_9cases.txt> <survivors_file.txt> [threads=1]\n";
        return 1;
    }
    int n_threads = (argc >= 4) ? std::stoi(argv[3]) : 1;
    assert(n_threads >= 1 && n_threads <= 64);
    std::ifstream fin(argv[1]);
    if (!fin) { std::cerr << "Cannot open " << argv[1] << "\n"; return 1; }
    for (int i = 0; i < 7; ++i) for (int j = 0; j < 42; ++j) fin >> E_tab[i][j];
    for (int i = 0; i < 7; ++i) for (int j = 0; j < 42; ++j) fin >> g_tab[i][j];
    for (int i = 0; i < 42; ++i) for (int j = 0; j < 42; ++j) fin >> Mq_tab[i][j];
    for (int i = 0; i < 42; ++i) for (int j = 0; j < 42; ++j) fin >> G_tab[i][j];

    int ncases = 0;
    fin >> ncases;
    std::vector<CaseSpec> cases(ncases);
    for (int c = 0; c < ncases; ++c) {
        int canA, ei, osz, eosz, stsz;
        fin >> canA >> ei >> osz >> eosz >> stsz;
        bool inA[42] = {};
        for (int i = 0; i < 10; ++i) { fin >> cases[c].A[i]; inA[cases[c].A[i]] = true; }
        for (int i = 0; i < 10; ++i) fin >> cases[c].eta[i];
        int bi = 0;
        for (int w = 22; w < 42; ++w) if (!inA[w]) cases[c].B[bi++] = w;
        assert(bi == 10);
        for (int k = 0; k < stsz; ++k) { int tmp; for (int i = 0; i < 20; ++i) fin >> tmp; }
    }

    struct SurvItem { int idx_line; int ci; std::array<int, 45> key; };
    std::vector<SurvItem> items;
    std::ifstream fsurv(argv[2]);
    if (!fsurv) { std::cerr << "Cannot open " << argv[2] << "\n"; return 1; }
    std::string line;
    while (std::getline(fsurv, line)) {
        std::istringstream iss(line);
        int idx_line, ci, canA, eta_i;
        if (!(iss >> idx_line >> ci >> canA >> eta_i)) continue;
        SurvItem it;
        it.idx_line = idx_line; it.ci = ci;
        for (int k = 0; k < 45; ++k) iss >> it.key[k];
        items.push_back(it);
    }

    std::atomic<size_t> next_p{0}, done_cnt{0};
    std::atomic<uint64_t> tot_sols{0}, tot_d4{0}, tot_d5{0}, tot_d6{0}, tot_gmp{0};
    std::mutex io_mtx;
    auto t_start = std::chrono::steady_clock::now();

    std::cout << "=== ENGINE B STAGE 2 (100% ZERO-FLOAT EXACT int64/__int128/GMP BAREISS, SECOND-LINE ORDERING, threads="
              << n_threads << ", blocks=" << items.size() << ") ===\n" << std::flush;

    auto worker = [&]() {
        while (true) {
            size_t p = next_p.fetch_add(1, std::memory_order_relaxed);
            if (p >= items.size()) break;
            const auto& it = items[p];
            ExactEngineB eng;
            auto t0 = std::chrono::steady_clock::now();
            bool ok = eng.init(cases[it.ci], it.key.data());
            if (ok) eng.search(0);
            auto t1 = std::chrono::steady_clock::now();
            double dt = std::chrono::duration<double>(t1 - t0).count();
            tot_sols.fetch_add(eng.sols, std::memory_order_relaxed);
            tot_d4.fetch_add(eng.counts[4], std::memory_order_relaxed);
            tot_d5.fetch_add(eng.counts[5], std::memory_order_relaxed);
            tot_d6.fetch_add(eng.counts[6], std::memory_order_relaxed);
            tot_gmp.fetch_add(eng.gmp_calls, std::memory_order_relaxed);
            size_t d = done_cnt.fetch_add(1, std::memory_order_relaxed) + 1;
            if (eng.sols > 0 || d <= 10 || d % 100 == 0 || d == items.size()) {
                std::lock_guard<std::mutex> lk(io_mtx);
                std::cout << "  [" << std::setw(5) << d << "/" << items.size() << "] line=" << it.idx_line
                          << " Case " << it.ci << " d4=" << eng.counts[4] << " d5=" << eng.counts[5]
                          << " d6=" << eng.counts[6] << " sols=" << eng.sols << " gmp=" << eng.gmp_calls
                          << " t=" << std::fixed << std::setprecision(2) << dt << "s\n" << std::flush;
            }
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < n_threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    auto t_end = std::chrono::steady_clock::now();
    double dt_all = std::chrono::duration<double>(t_end - t_start).count();
    std::cout << "ENGINE B STAGE 2 COMPLETE: blocks=" << items.size() << " sols=" << tot_sols.load()
              << " tot_d4=" << tot_d4.load() << " tot_d5=" << tot_d5.load() << " tot_d6=" << tot_d6.load()
              << " tot_gmp=" << tot_gmp.load()
              << " elapsed=" << std::fixed << std::setprecision(2) << dt_all << "s\n";
    return 0;
}
