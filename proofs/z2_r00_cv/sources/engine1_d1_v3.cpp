// Engine 1 (Phase 7 D1) — certified upward-only interval CD08 with exact integer
// kernel basis K + PD-pivot bordering, exact __int128 / BigInt fraction-free
// Bareiss fallback, sQ-first lazy parent preparation, inline right-to-left F7
// RREF, exact 7-adic Leg49 + Rank2_49 + Val7_Odd, pre-CD08 Lean laws, canonical
// line hierarchy, and D1 dynamic-triangle symmetry reduction.
//
// Compile:
//   clang++ -O3 -std=c++17 -ffp-contract=off -fno-fast-math -frounding-math
//           -Wall -Wextra -o build/engine1_d1 code/engine1_d1.cpp
#include <algorithm>
#include <array>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#include <gmp.h>

using i128 = __int128;
static constexpr int kCap = 48;
static constexpr int kFN = 48;
static constexpr int kR13 = 13;
static const int kInv7[7] = {0, 1, 4, 5, 2, 3, 6};

// Projector indices in Geo::C: 0=sS, 1=sQ, 2=rS, 3=rQ.
// Kill-rate short-circuit evaluation order: sQ -> sS -> rS -> rQ.
static constexpr int kEvalOrder[4] = {1, 0, 2, 3};

enum ModeId : int {
    MODE_I = 1,
    MODE_II = 2,
    MODE_III = 3,
    MODE_D1 = 4,
};

static void die(const std::string& m) {
    std::fprintf(stderr, "engine1: %s\n", m.c_str());
    std::exit(2);
}

static int mod7(int x) {
    int r = x % 7;
    if (r < 0) r += 7;
    return r;
}
static int mod49(int64_t x) {
    int r = static_cast<int>(x % 49);
    if (r < 0) r += 49;
    return r;
}
static int mod343(int64_t x) {
    int r = static_cast<int>(x % 343);
    if (r < 0) r += 343;
    return r;
}
static bool is_qr(int d) {
    d = mod7(d);
    return d == 1 || d == 2 || d == 4;
}

// ---------------------------------------------------------------- rounding / intervals
struct Iv {
    double nl = 0, hi = 0;  // value in [-nl, hi]
    bool ok = false;
    double lo() const { return -nl; }
};

static double barrier(double x) {
#if defined(__aarch64__)
    asm volatile("" : "+w"(x));
#elif defined(__x86_64__) || defined(__SSE2__)
    asm volatile("" : "+x"(x));
#else
    asm volatile("" : "+m"(x));
#endif
    return x;
}

static Iv iv_point(double x) {
    Iv r;
    r.nl = barrier(-x);
    r.hi = barrier(x);
    r.ok = true;
    return r;
}
static Iv iv_int(int v) { return iv_point(static_cast<double>(v)); }

static Iv iv_add(Iv a, Iv b) {
    if (!a.ok || !b.ok) return {};
    Iv r;
    r.nl = barrier(a.nl + b.nl);
    r.hi = barrier(a.hi + b.hi);
    r.ok = true;
    return r;
}
static Iv iv_neg(Iv a) {
    if (!a.ok) return {};
    Iv r;
    r.nl = a.hi;
    r.hi = a.nl;
    r.ok = true;
    return r;
}
static Iv iv_sub(Iv a, Iv b) { return iv_add(a, iv_neg(b)); }

static Iv iv_mul(Iv a, Iv b) {
    if (!a.ok || !b.ok) return {};
    double alo = barrier(-a.nl), ahi = a.hi, blo = barrier(-b.nl), bhi = b.hi;
    double p0 = barrier(alo * blo), p1 = barrier(alo * bhi);
    double p2 = barrier(ahi * blo), p3 = barrier(ahi * bhi);
    double n0 = barrier((-alo) * blo), n1 = barrier((-alo) * bhi);
    double n2 = barrier((-ahi) * blo), n3 = barrier((-ahi) * bhi);
    double hi = p0;
    if (p1 > hi) hi = p1;
    if (p2 > hi) hi = p2;
    if (p3 > hi) hi = p3;
    double nl = n0;
    if (n1 > nl) nl = n1;
    if (n2 > nl) nl = n2;
    if (n3 > nl) nl = n3;
    Iv r;
    r.nl = nl;
    r.hi = hi;
    r.ok = true;
    return r;
}

static Iv iv_inv(Iv b) {
    if (!b.ok) return {};
    double lo = barrier(-b.nl), hi = b.hi;
    if (!(lo > 0.0 || hi < 0.0)) return {};
    Iv r;
    r.hi = barrier(1.0 / lo);
    r.nl = barrier((-1.0) / hi);
    r.ok = true;
    return r;
}
static Iv iv_div(Iv a, Iv b) { return iv_mul(a, iv_inv(b)); }

static Iv iv_sqrt(Iv a) {
    if (!a.ok) return {};
    double lo = barrier(-a.nl), hi = a.hi;
    if (!(lo >= 0.0) || !(hi >= lo)) return {};
    if (lo == 0.0 && hi == 0.0) return iv_point(0.0);
    if (!(lo > 0.0)) {
        double su = barrier(std::sqrt(barrier(hi)));
        Iv r;
        r.nl = 0;
        r.hi = su;
        r.ok = true;
        return r;
    }
    double su = barrier(std::sqrt(barrier(hi)));
    double s_up = barrier(std::sqrt(barrier(lo)));
    if (!(s_up > 0.0)) return {};
    double neg_quot = barrier((-lo) / s_up);
    double lower = barrier(-neg_quot);
    if (!(lower <= su)) return {};
    Iv r;
    r.nl = barrier(-lower);
    r.hi = su;
    r.ok = true;
    return r;
}

static void split_double(double x, i128& num, int& exp2) {
    uint64_t u;
    std::memcpy(&u, &x, 8);
    int sign = static_cast<int>(u >> 63);
    int be = static_cast<int>((u >> 52) & 2047);
    uint64_t frac = u & ((1ULL << 52) - 1);
    if (be == 0 || be == 2047) {
        num = 0;
        exp2 = 0;
        return;
    }
    uint64_t mant = frac | (1ULL << 52);
    exp2 = be - 1023 - 52;
    num = static_cast<i128>(mant);
    if (sign) num = -num;
}

static int cmp_rat_double(i128 n, i128 d, double x) {
    if (x == 0.0) {
        if (n < 0) return -1;
        if (n > 0) return 1;
        return 0;
    }
    i128 xn;
    int e;
    split_double(x, xn, e);
    if (xn == 0) {
        if (n < 0) return -1;
        if (n > 0) return 1;
        return 0;
    }
    if (e >= 0) {
        i128 rhs = xn;
        for (int i = 0; i < e; ++i) rhs *= 2;
        i128 prod = rhs * d;
        if (n < prod) return -1;
        if (n > prod) return 1;
        return 0;
    } else {
        i128 lhs = n;
        for (int i = 0; i < -e; ++i) lhs *= 2;
        i128 rhs = xn * d;
        if (lhs < rhs) return -1;
        if (lhs > rhs) return 1;
        return 0;
    }
}

static bool iv_contains_rat(Iv v, i128 n, i128 d) {
    if (!v.ok || d <= 0) return false;
    int c_hi = cmp_rat_double(n, d, v.hi);
    int c_lo = cmp_rat_double(n, d, v.lo());
    return c_lo >= 0 && c_hi <= 0;
}

static void require_round(int mode, const char* name) {
    asm volatile("" ::: "memory");
    if (std::fesetround(mode) != 0) die(std::string("fesetround failed ") + name);
    if (std::fegetround() != mode) die(std::string("fegetround mismatch ") + name);
    asm volatile("" ::: "memory");
}

static void rounding_self_test() {
    require_round(FE_UPWARD, "up");
    require_round(FE_DOWNWARD, "down");
    require_round(FE_TONEAREST, "near");
    require_round(FE_UPWARD, "up2");
    double one = barrier(1.0), eps = barrier(1e-17), two = barrier(2.0), three = barrier(3.0);
    double x = barrier(barrier(one) + barrier(eps));
    if (!(x > 1.0)) die("upward 1+1e-17 did not increase");
    double su = barrier(std::sqrt(barrier(two)));
    require_round(FE_DOWNWARD, "down2");
    double y = barrier(barrier(one) + barrier(eps));
    if (!(y == 1.0)) die("downward 1+1e-17 was not flushed to 1");
    double z = barrier(barrier(one) - barrier(eps));
    if (!(z < 1.0)) die("downward 1-1e-17 did not decrease");
    double sd = barrier(std::sqrt(barrier(two)));
    if (!(sd < su)) die("sqrt(2) did not strictly bracket");
    require_round(FE_UPWARD, "up3");
    double u = barrier(barrier(one) / barrier(three));
    require_round(FE_DOWNWARD, "down3");
    double d = barrier(barrier(one) / barrier(three));
    if (!(d < u)) die("1/3 did not strictly bracket");
    if (cmp_rat_double(1, 3, d) <= 0) die("down 1/3 not below 1/3");
    if (cmp_rat_double(1, 3, u) >= 0) die("up 1/3 not above 1/3");
    require_round(FE_UPWARD, "up-hold");
}

static i128 igcd(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    if (a == 0) return b == 0 ? 1 : b;
    if (b == 0) return a;
    int shift = 0;
    while (((a | b) & 1) == 0) {
        a >>= 1;
        b >>= 1;
        ++shift;
    }
    while ((a & 1) == 0) a >>= 1;
    do {
        while ((b & 1) == 0) b >>= 1;
        if (a > b) {
            i128 t = a;
            a = b;
            b = t;
        }
        b -= a;
    } while (b);
    return a << shift;
}

struct Fr {
    i128 n = 0, d = 1;
};

static int bits128(i128 x) {
    if (x < 0) x = -x;
    if (x == 0) return 0;
    auto hi = static_cast<uint64_t>(static_cast<unsigned __int128>(x) >> 64);
    auto lo = static_cast<uint64_t>(x);
    if (hi) return 128 - __builtin_clzll(hi);
    return 64 - __builtin_clzll(lo);
}

static bool fr_norm(i128 n, i128 d, Fr& o) {
    if (d == 0) return false;
    if (d < 0) {
        n = -n;
        d = -d;
    }
    if (n == 0) {
        o = {0, 1};
        return true;
    }
    i128 g = igcd(n, d);
    o = {n / g, d / g};
    return true;
}
static bool fr_sub(Fr a, Fr b, Fr& o) {
    if (bits128(a.n) + bits128(b.d) > 120 || bits128(b.n) + bits128(a.d) > 120 ||
        bits128(a.d) + bits128(b.d) > 120)
        return false;
    return fr_norm(a.n * b.d - b.n * a.d, a.d * b.d, o);
}
static bool fr_mul(Fr a, Fr b, Fr& o) {
    if (bits128(a.n) + bits128(b.n) > 120 || bits128(a.d) + bits128(b.d) > 120) return false;
    return fr_norm(a.n * b.n, a.d * b.d, o);
}
static bool fr_div(Fr a, Fr b, Fr& o) {
    if (b.n == 0) return false;
    if (bits128(a.n) + bits128(b.d) > 120 || bits128(a.d) + bits128(b.n) > 120) return false;
    return fr_norm(a.n * b.d, a.d * b.n, o);
}
static int fr_cmp(Fr a, Fr b) {
    int sa = (a.n > 0) - (a.n < 0);
    int sb = (b.n > 0) - (b.n < 0);
    if (sa != sb) return (sa < sb) ? -1 : (sa == sb ? 0 : 1);
    if (sa == 0) return 0;
    i128 an = sa < 0 ? -a.n : a.n;
    i128 bn = sb < 0 ? -b.n : b.n;
    int c;
    if (bits128(an) + bits128(b.d) < 126 && bits128(bn) + bits128(a.d) < 126) {
        i128 x = an * b.d - bn * a.d;
        c = (x > 0) - (x < 0);
    } else {
        i128 qA = an / a.d, rA = an % a.d;
        i128 qB = bn / b.d, rB = bn % b.d;
        if (qA != qB) c = qA > qB ? 1 : -1;
        else if (rA == 0 && rB == 0) c = 0;
        else c = fr_cmp(Fr{rA, a.d}, Fr{rB, b.d});
    }
    return sa < 0 ? -c : c;
}
static Fr fr_int(int v) { return Fr{v, 1}; }

static uint64_t g_rng = 20261129ULL;
static uint64_t xorshift() {
    g_rng ^= g_rng << 7;
    g_rng ^= g_rng >> 9;
    g_rng ^= g_rng << 8;
    return g_rng;
}

static void interval_random_test() {
    require_round(FE_UPWARD, "rand");
    int bad = 0;
    for (int t = 0; t < 5000; ++t) {
        int op = static_cast<int>(xorshift() % 5);
        int a = static_cast<int>(xorshift() % 41) - 20;
        int b = static_cast<int>(xorshift() % 41) - 20;
        Iv ia = iv_int(a), ib = iv_int(b), ir;
        i128 n = 0, d = 1;
        if (op == 0) {
            ir = iv_add(ia, ib);
            n = a + b;
        } else if (op == 1) {
            ir = iv_sub(ia, ib);
            n = a - b;
        } else if (op == 2) {
            ir = iv_mul(ia, ib);
            n = static_cast<i128>(a) * b;
        } else if (op == 3) {
            if (b == 0) b = 1;
            ib = iv_int(b);
            ir = iv_div(ia, ib);
            n = a;
            d = b < 0 ? -b : b;
            if (b < 0) n = -n;
        } else {
            int s = 1 + static_cast<int>(xorshift() % 50);
            ir = iv_sqrt(iv_int(s));
            if (!ir.ok || !(ir.lo() >= 0.0)) {
                ++bad;
                continue;
            }
            i128 ln, hn;
            int le, he;
            split_double(ir.lo(), ln, le);
            split_double(ir.hi, hn, he);
            auto sq_le = [&](i128 num, int e, int rhs) {
                if (num < 0) num = -num;
                i128 sq = num * num;
                int e2 = e * 2;
                if (e2 >= 0) {
                    i128 v = sq;
                    for (int i = 0; i < e2; ++i) v *= 2;
                    return v <= rhs;
                } else {
                    i128 r = static_cast<i128>(rhs);
                    for (int i = 0; i < -e2; ++i) r *= 2;
                    return sq <= r;
                }
            };
            if (!sq_le(ln, le, s) || sq_le(hn, he, s - 1)) ++bad;
            continue;
        }
        if (!ir.ok || !iv_contains_rat(ir, n, d)) ++bad;
    }
    if (bad) die("interval random test failed: " + std::to_string(bad));
}

// ---------------------------------------------------------------- BigInt (fallback only)
struct Big {
    int sgn = 0;
    std::vector<uint32_t> w;
    static Big from_i64(int64_t x) {
        Big b;
        if (x == 0) return b;
        uint64_t u = x < 0 ? static_cast<uint64_t>(-x) : static_cast<uint64_t>(x);
        b.sgn = x < 0 ? -1 : 1;
        b.w.push_back(static_cast<uint32_t>(u));
        if (u >> 32) b.w.push_back(static_cast<uint32_t>(u >> 32));
        return b;
    }
    static Big from_i128(i128 x) {
        if (x == 0) return {};
        int sgn = x < 0 ? -1 : 1;
        unsigned __int128 u =
            x < 0 ? static_cast<unsigned __int128>(-x) : static_cast<unsigned __int128>(x);
        Big b;
        b.sgn = sgn;
        for (int i = 0; i < 4 && u; ++i) {
            b.w.push_back(static_cast<uint32_t>(u));
            u >>= 32;
        }
        return b;
    }
    int bits() const {
        if (sgn == 0 || w.empty()) return 0;
        int b = (static_cast<int>(w.size()) - 1) * 32;
        uint32_t h = w.back();
        while (h) {
            h >>= 1;
            ++b;
        }
        return b;
    }
};

static int big_cmp_abs(const Big& a, const Big& b) {
    if (a.w.size() != b.w.size()) return a.w.size() < b.w.size() ? -1 : 1;
    for (int i = static_cast<int>(a.w.size()) - 1; i >= 0; --i) {
        if (a.w[i] != b.w[i]) return a.w[i] < b.w[i] ? -1 : 1;
    }
    return 0;
}
static int big_cmp(const Big& a, const Big& b) {
    if (a.sgn != b.sgn) return a.sgn < b.sgn ? -1 : 1;
    if (a.sgn == 0) return 0;
    int c = big_cmp_abs(a, b);
    return a.sgn < 0 ? -c : c;
}
static void big_trim(Big& a) {
    while (!a.w.empty() && a.w.back() == 0) a.w.pop_back();
    if (a.w.empty()) a.sgn = 0;
}
static Big big_abs(Big a) {
    if (a.sgn < 0) a.sgn = 1;
    return a;
}
static Big big_add_abs(const Big& a, const Big& b) {
    Big o;
    o.sgn = 1;
    uint64_t c = 0;
    size_t n = std::max(a.w.size(), b.w.size());
    o.w.resize(n + 1);
    for (size_t i = 0; i < o.w.size(); ++i) {
        c += (i < a.w.size() ? a.w[i] : 0);
        c += (i < b.w.size() ? b.w[i] : 0);
        o.w[i] = static_cast<uint32_t>(c);
        c >>= 32;
    }
    big_trim(o);
    return o;
}
static Big big_sub_abs(const Big& a, const Big& b) {  // |a| >= |b|
    Big o;
    o.sgn = 1;
    o.w.resize(a.w.size());
    int64_t br = 0;
    for (size_t i = 0; i < a.w.size(); ++i) {
        int64_t av = a.w[i];
        int64_t bv = i < b.w.size() ? b.w[i] : 0;
        int64_t d = av - bv - br;
        if (d < 0) {
            d += (1LL << 32);
            br = 1;
        } else {
            br = 0;
        }
        o.w[i] = static_cast<uint32_t>(d);
    }
    big_trim(o);
    return o;
}
static Big big_add(const Big& a, const Big& b) {
    if (a.sgn == 0) return b;
    if (b.sgn == 0) return a;
    if (a.sgn == b.sgn) {
        Big o = big_add_abs(a, b);
        o.sgn = a.sgn;
        return o;
    }
    int c = big_cmp_abs(a, b);
    if (c == 0) return {};
    if (c > 0) {
        Big o = big_sub_abs(a, b);
        o.sgn = a.sgn;
        return o;
    }
    Big o = big_sub_abs(b, a);
    o.sgn = b.sgn;
    return o;
}
static Big big_neg(Big a) {
    a.sgn = -a.sgn;
    return a;
}
static Big big_sub(const Big& a, const Big& b) { return big_add(a, big_neg(b)); }
static Big big_mul(const Big& a, const Big& b) {
    if (a.sgn == 0 || b.sgn == 0) return {};
    Big o;
    o.sgn = a.sgn * b.sgn;
    o.w.assign(a.w.size() + b.w.size(), 0);
    for (size_t i = 0; i < a.w.size(); ++i) {
        uint64_t c = 0;
        for (size_t j = 0; j < b.w.size() || c; ++j) {
            unsigned __int128 cur = o.w[i + j];
            cur += c;
            if (j < b.w.size())
                cur += static_cast<unsigned __int128>(a.w[i]) * b.w[j];
            o.w[i + j] = static_cast<uint32_t>(cur);
            c = static_cast<uint64_t>(cur >> 32);
        }
    }
    big_trim(o);
    return o;
}
static void big_shl1(Big& a) {
    uint32_t c = 0;
    for (size_t i = 0; i < a.w.size(); ++i) {
        uint32_t n = (a.w[i] << 1) | c;
        c = a.w[i] >> 31;
        a.w[i] = n;
    }
    if (c) a.w.push_back(c);
}
static void big_divmod(const Big& a, const Big& b, Big& q, Big& r) {
    if (b.sgn == 0) die("BigInt division by zero");
    q = {};
    r = {};
    if (a.sgn == 0) return;
    Big ba = big_abs(b);
    int e = a.bits();
    for (int bit = e - 1; bit >= 0; --bit) {
        big_shl1(r);
        size_t limb = static_cast<size_t>(bit / 32);
        int off = bit % 32;
        if (limb < a.w.size() && ((a.w[limb] >> off) & 1U)) {
            if (r.sgn == 0) {
                r.sgn = 1;
                r.w = {1};
            } else {
                uint64_t c = 1;
                for (size_t i = 0; i < r.w.size() && c; ++i) {
                    c += r.w[i];
                    r.w[i] = static_cast<uint32_t>(c);
                    c >>= 32;
                }
                if (c) r.w.push_back(static_cast<uint32_t>(c));
            }
        }
        if (big_cmp_abs(r, ba) >= 0 && r.sgn != 0) {
            r = big_sub_abs(r, ba);
            size_t ql = static_cast<size_t>(bit / 32);
            if (q.w.size() <= ql) q.w.resize(ql + 1);
            q.w[ql] |= (1U << off);
            q.sgn = 1;
        }
    }
    big_trim(q);
    big_trim(r);
    if ((a.sgn * b.sgn) < 0 && q.sgn) q.sgn = -q.sgn;
}
static Big big_gcd(Big a, Big b) {
    a = big_abs(a);
    b = big_abs(b);
    if (a.sgn == 0) return b.sgn == 0 ? Big::from_i64(1) : b;
    while (b.sgn != 0) {
        Big q, r;
        big_divmod(a, b, q, r);
        a = std::move(b);
        b = std::move(r);
    }
    return a.sgn == 0 ? Big::from_i64(1) : a;
}
static bool big_to_i64_bounded(const Big& x, int64_t lim, int64_t& out) {
    if (x.sgn == 0) {
        out = 0;
        return true;
    }
    if (x.bits() > 62) return false;
    uint64_t u = x.w[0];
    if (x.w.size() > 1) u |= (static_cast<uint64_t>(x.w[1]) << 32);
    if (u > static_cast<uint64_t>(lim)) return false;
    out = (x.sgn < 0) ? -static_cast<int64_t>(u) : static_cast<int64_t>(u);
    return true;
}

// ---------------------------------------------------------------- global counters
static uint64_t g_fallback_bigint = 0;
static int g_max_bits = 0;
static uint64_t g_killed_laws = 0, g_killed_f7 = 0;
static uint64_t g_killed_leg49 = 0, g_killed_val7 = 0;
static uint64_t g_killed_iv_schur = 0, g_killed_iv_rank = 0, g_killed_iv_free = 0;
static uint64_t g_accepted_iv_fast = 0, g_fb_bareiss = 0, g_raw_cands = 0;
static uint64_t g_audit_n = 0;
static int g_self_audit = 0;
static uint64_t g_cd08_epoch = 0;
static uint64_t g_rec_calls = 0;
static int64_t g_us_enum = 0, g_us_filt = 0;

static bool mul_i(i128 a, i128 b, i128& o) {
    if (a == 0 || b == 0) {
        o = 0;
        return true;
    }
    unsigned __int128 ua =
        a < 0 ? static_cast<unsigned __int128>(-a) : static_cast<unsigned __int128>(a);
    unsigned __int128 ub =
        b < 0 ? static_cast<unsigned __int128>(-b) : static_cast<unsigned __int128>(b);
    if ((a < 0 && ua == 0) || (b < 0 && ub == 0)) return false;
    unsigned __int128 p = ua * ub;
    if (ub && p / ub != ua) return false;
    if (p > (static_cast<unsigned __int128>(1) << 126)) return false;
    o = ((a < 0) ^ (b < 0)) ? -static_cast<i128>(p) : static_cast<i128>(p);
    return true;
}

static bool add_i(i128 a, i128 b, i128& o) {
    static constexpr i128 kLim = (static_cast<i128>(1) << 125);
    if (a > kLim || a < -kLim || b > kLim || b < -kLim) return false;
    o = a + b;
    return true;
}

using u128 = unsigned __int128;

struct U256 {
    uint64_t w[4];
};

static inline u128 abs_u128(i128 a) {
    return a < 0 ? (~static_cast<u128>(a) + static_cast<u128>(1)) : static_cast<u128>(a);
}

static inline U256 u256_mul128(u128 a, u128 b) {
    uint64_t a0 = static_cast<uint64_t>(a);
    uint64_t a1 = static_cast<uint64_t>(a >> 64);
    uint64_t b0 = static_cast<uint64_t>(b);
    uint64_t b1 = static_cast<uint64_t>(b >> 64);
    u128 p00 = static_cast<u128>(a0) * b0;
    u128 p01 = static_cast<u128>(a0) * b1;
    u128 p10 = static_cast<u128>(a1) * b0;
    u128 p11 = static_cast<u128>(a1) * b1;
    U256 r;
    r.w[0] = static_cast<uint64_t>(p00);
    u128 mid = (p00 >> 64) + static_cast<uint64_t>(p01) + static_cast<uint64_t>(p10);
    r.w[1] = static_cast<uint64_t>(mid);
    u128 hi = (mid >> 64) + (p01 >> 64) + (p10 >> 64) + static_cast<uint64_t>(p11);
    r.w[2] = static_cast<uint64_t>(hi);
    r.w[3] = static_cast<uint64_t>((hi >> 64) + (p11 >> 64));
    return r;
}

static inline int u256_cmp(const U256& a, const U256& b) {
    for (int i = 3; i >= 0; --i) {
        if (a.w[i] != b.w[i]) return a.w[i] < b.w[i] ? -1 : 1;
    }
    return 0;
}

static inline bool u256_add(const U256& a, const U256& b, U256& out) {
    u128 carry = 0;
    for (int i = 0; i < 4; ++i) {
        u128 s = static_cast<u128>(a.w[i]) + b.w[i] + carry;
        out.w[i] = static_cast<uint64_t>(s);
        carry = s >> 64;
    }
    return carry == 0;
}

static inline U256 u256_sub(const U256& a, const U256& b) {
    U256 out;
    uint64_t borrow = 0;
    for (int i = 0; i < 4; ++i) {
        u128 sub = static_cast<u128>(b.w[i]) + borrow;
        if (a.w[i] >= sub) {
            out.w[i] = static_cast<uint64_t>(static_cast<u128>(a.w[i]) - sub);
            borrow = 0;
        } else {
            out.w[i] = static_cast<uint64_t>((static_cast<u128>(1) << 64) + a.w[i] - sub);
            borrow = 1;
        }
    }
    return out;
}

static inline void u256_shl1(U256& a) {
    a.w[3] = (a.w[3] << 1) | (a.w[2] >> 63);
    a.w[2] = (a.w[2] << 1) | (a.w[1] >> 63);
    a.w[1] = (a.w[1] << 1) | (a.w[0] >> 63);
    a.w[0] <<= 1;
}

static bool elim_ff_u256(i128 piv, i128 aij, i128 aik, i128 akj, i128 prev, i128& out) {
    if (prev == 0) return false;
    bool p1_zero = (piv == 0 || aij == 0);
    bool p2_zero = (aik == 0 || akj == 0);
    bool s1 = !p1_zero && ((piv < 0) ^ (aij < 0));
    bool s2 = !p2_zero && !((aik < 0) ^ (akj < 0));
    U256 m1 = p1_zero ? U256{{0, 0, 0, 0}} : u256_mul128(abs_u128(piv), abs_u128(aij));
    U256 m2 = p2_zero ? U256{{0, 0, 0, 0}} : u256_mul128(abs_u128(aik), abs_u128(akj));
    bool num_neg = false;
    U256 num_mag{{0, 0, 0, 0}};
    if (p1_zero && p2_zero) {
        out = 0;
        return true;
    } else if (p1_zero) {
        num_neg = s2;
        num_mag = m2;
    } else if (p2_zero) {
        num_neg = s1;
        num_mag = m1;
    } else if (s1 == s2) {
        if (!u256_add(m1, m2, num_mag)) return false;
        num_neg = s1;
    } else {
        int cmp = u256_cmp(m1, m2);
        if (cmp == 0) {
            out = 0;
            return true;
        } else if (cmp > 0) {
            num_mag = u256_sub(m1, m2);
            num_neg = s1;
        } else {
            num_mag = u256_sub(m2, m1);
            num_neg = s2;
        }
    }
    int hi_limb = 3;
    while (hi_limb > 0 && num_mag.w[hi_limb] == 0) --hi_limb;
    if (num_mag.w[hi_limb] == 0) {
        out = 0;
        return true;
    }
    int hi_bit = hi_limb * 64 + (63 - __builtin_clzll(num_mag.w[hi_limb]));
    u128 d = abs_u128(prev);
    U256 dv{{static_cast<uint64_t>(d), static_cast<uint64_t>(d >> 64), 0, 0}};
    U256 rem{{0, 0, 0, 0}};
    U256 q{{0, 0, 0, 0}};
    for (int b = hi_bit; b >= 0; --b) {
        u256_shl1(rem);
        if ((num_mag.w[b >> 6] >> (b & 63)) & 1ULL) rem.w[0] |= 1ULL;
        if (u256_cmp(rem, dv) >= 0) {
            rem = u256_sub(rem, dv);
            q.w[b >> 6] |= (1ULL << (b & 63));
        }
    }
    if (rem.w[0] || rem.w[1] || rem.w[2] || rem.w[3]) return false;
    if (q.w[2] || q.w[3] || (q.w[1] >> 61)) return false;
    u128 uq = (static_cast<u128>(q.w[1]) << 64) | q.w[0];
    bool out_neg = (uq != 0) && (num_neg ^ (prev < 0));
    out = out_neg ? -static_cast<i128>(uq) : static_cast<i128>(uq);
    return true;
}

static bool elim_ff(i128 piv, i128 aij, i128 aik, i128 akj, i128 prev, i128& out) {
    if (prev == 0) return false;
    i128 p1, p2;
    if (mul_i(piv, aij, p1) && mul_i(aik, akj, p2)) {
        i128 num;
        if (add_i(p1, -p2, num)) {
            if (num % prev != 0) return false;
            out = num / prev;
            return true;
        }
    }
    return elim_ff_u256(piv, aij, aik, akj, prev, out);
}

// Fraction-free symmetric Bareiss. Returns 1 PSD, 0 not, -1 overflow.
static int bareiss_i128(const int* A0, int stride, int n, int& rank) {
    i128 A[kCap][kCap];
    if (n > kCap) return -1;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) A[i][j] = A0[i * stride + j];
    i128 prev = 1;
    rank = 0;
    for (int k = 0; k < n; ++k) {
        int p = k;
        for (int i = k + 1; i < n; ++i)
            if (A[i][i] > A[p][p]) p = i;
        if (p != k) {
            for (int j = 0; j < n; ++j) std::swap(A[k][j], A[p][j]);
            for (int i = 0; i < n; ++i) std::swap(A[i][k], A[i][p]);
        }
        i128 piv = A[k][k];
        int pb = bits128(piv);
        if (pb > g_max_bits) g_max_bits = pb;
        if (piv < 0) return 0;
        if (piv == 0) {
            for (int i = k; i < n; ++i)
                for (int j = k; j < n; ++j)
                    if (A[i][j] != 0) return 0;
            return 1;
        }
        ++rank;
        if (k + 1 == n) return 1;
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j <= i; ++j) {
                i128 upd;
                if (!elim_ff(piv, A[i][j], A[i][k], A[k][j], prev, upd)) return -1;
                A[i][j] = upd;
                A[j][i] = upd;
            }
        }
        prev = piv;
    }
    return 1;
}

static int bareiss_big(const int* A0, int stride, int n, int& rank) {
    ++g_fallback_bigint;
    std::vector<std::vector<Big>> A(n, std::vector<Big>(n));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) A[i][j] = Big::from_i64(A0[i * stride + j]);
    Big prev = Big::from_i64(1);
    rank = 0;
    for (int k = 0; k < n; ++k) {
        int p = k;
        for (int i = k + 1; i < n; ++i)
            if (big_cmp(A[i][i], A[p][p]) > 0) p = i;
        if (p != k) {
            for (int j = 0; j < n; ++j) std::swap(A[k][j], A[p][j]);
            for (int i = 0; i < n; ++i) std::swap(A[i][k], A[i][p]);
        }
        Big piv = A[k][k];
        int pb = piv.bits();
        if (pb > g_max_bits) g_max_bits = pb;
        if (piv.sgn < 0) return 0;
        if (piv.sgn == 0) {
            for (int i = k; i < n; ++i)
                for (int j = k; j < n; ++j)
                    if (A[i][j].sgn != 0) return 0;
            return 1;
        }
        ++rank;
        if (k + 1 == n) return 1;
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j <= i; ++j) {
                Big num = big_sub(big_mul(piv, A[i][j]), big_mul(A[i][k], A[k][j]));
                Big q, r;
                big_divmod(num, prev, q, r);
                if (r.sgn != 0) die("BigInt Bareiss rem != 0");
                A[i][j] = q;
                A[j][i] = q;
            }
        }
        prev = piv;
    }
    return 1;
}

static int psd_rank(const int* A, int stride, int n, int& rank) {
    if (n == 0) {
        rank = 0;
        return 1;
    }
    int rc = bareiss_i128(A, stride, n, rank);
    if (rc >= 0) return rc;
    return bareiss_big(A, stride, n, rank);
}

static bool psd_weak(const int* A, int stride, int n, int rmax) {
    int rank = 0;
    int ok = psd_rank(A, stride, n, rank);
    return ok == 1 && rank <= rmax;
}

static void bareiss_self_test() {
    uint64_t rng = 7;
    auto nxt = [&]() {
        rng = rng * 6364136223846793005ULL + 1;
        return static_cast<int>((rng >> 33) % 9) - 4;
    };
    for (int t = 0; t < 200; ++t) {
        int n = 2 + (t % 5);
        int A[8 * 8] = {};
        for (int i = 0; i < n; ++i)
            for (int j = i; j < n; ++j) {
                int v = nxt();
                A[i * 8 + j] = A[j * 8 + i] = v;
            }
        Fr W[8][8];
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) W[i][j] = fr_int(A[i * 8 + j]);
        int active[8], na = n;
        for (int i = 0; i < n; ++i) active[i] = i;
        int orank = 0, opsd = 1;
        while (na && opsd) {
            int p = active[0];
            for (int t2 = 1; t2 < na; ++t2)
                if (fr_cmp(W[active[t2]][active[t2]], W[p][p]) > 0) p = active[t2];
            if (fr_cmp(W[p][p], fr_int(0)) < 0) {
                opsd = 0;
                break;
            }
            if (fr_cmp(W[p][p], fr_int(0)) == 0) {
                for (int a = 0; a < na && opsd; ++a)
                    for (int b = 0; b < na; ++b)
                        if (fr_cmp(W[active[a]][active[b]], fr_int(0)) != 0) opsd = 0;
                break;
            }
            ++orank;
            int nxti[8], nn = 0;
            for (int t2 = 0; t2 < na; ++t2)
                if (active[t2] != p) nxti[nn++] = active[t2];
            for (int ii = 0; ii < nn; ++ii) {
                int i = nxti[ii];
                Fr f;
                if (!fr_div(W[i][p], W[p][p], f)) die("self-test fr overflow");
                if (fr_cmp(f, fr_int(0)) != 0) {
                    for (int jj = 0; jj < nn; ++jj) {
                        int j = nxti[jj];
                        Fr pr, df;
                        if (!fr_mul(f, W[p][j], pr) || !fr_sub(W[i][j], pr, df)) die("self-test fr");
                        W[i][j] = df;
                    }
                }
            }
            na = nn;
            for (int t2 = 0; t2 < na; ++t2) active[t2] = nxti[t2];
        }
        int br = 0;
        int bp = psd_rank(A, 8, n, br);
        if (bp != opsd || (opsd && br != orank)) die("Bareiss self-test mismatch");
    }
    int I15[15 * 15] = {};
    for (int i = 0; i < 15; ++i) I15[i * 15 + i] = 1;
    if (!psd_weak(I15, 15, 15, 15)) die("I15 should pass");
    int I16[16 * 16] = {};
    for (int i = 0; i < 16; ++i) I16[i * 16 + i] = 1;
    if (psd_weak(I16, 16, 16, 15)) die("I16 should fail rmax 15");
    int indef[4] = {1, 0, 0, -1};
    if (psd_weak(indef, 2, 2, 5)) die("indefinite should fail");
    int bd[4] = {1, 1, 1, 1};
    if (!psd_weak(bd, 2, 2, 2)) die("schur 0 boundary should pass");
    int ncol[9] = {1, 0, 0, 0, 0, 1, 0, 1, 0};
    if (psd_weak(ncol, 3, 3, 5)) die("column-space failure should reject");
    // Exact 256-bit elim_ff self-test (values exceeding 64-bit so piv*aij > 128-bit):
    {
        i128 prev = (static_cast<i128>(1) << 75) + 123456789LL;
        i128 q_exp = -((static_cast<i128>(1) << 82) + 987654321LL);
        i128 piv = (static_cast<i128>(1) << 78) + 7777777LL;
        i128 aik = (static_cast<i128>(1) << 76) + 3333333LL;
        // Construct exact identity: piv*aij - aik*akj = prev * q_exp by choosing aij = prev*k1, akj = prev*k2
        i128 k1 = -13, k2 = 29;
        i128 aij = prev * k1;
        i128 akj = prev * k2;
        i128 want = piv * k1 - aik * k2;
        i128 got = 0;
        if (!elim_ff_u256(piv, aij, aik, akj, prev, got) || got != want)
            die("elim_ff_u256 exact identity failed");
        if (!elim_ff_u256(-piv, aij, -aik, akj, -prev, got) || got != want)
            die("elim_ff_u256 negated sign failed");
        if (elim_ff_u256(piv, aij + 1, aik, akj, prev, got))
            die("elim_ff_u256 non-divisible should fail");
        (void)q_exp;
    }
}

// ---------------------------------------------------------------- Parent Factor (Exact Kernel + Interval Cholesky)
struct Fact {
    bool psd = false;
    bool overflow = false;
    bool ker_exact_ok = false;
    bool iv = false;
    int n = 0, r = 0, nf = 0;
    int perm[kFN]{};
    int A[kFN][kFN]{};
    // Exact integer kernel basis for free columns F = perm[r..n-1]:
    // Column fi has K_piv[fi][j] at perm[j] (j=0..r-1), K_diag[fi] > 0 at perm[r+fi].
    int64_t K_piv[kFN][kFN]{};
    int64_t K_diag[kFN]{};
    // Outward-rounded interval Cholesky factor L of M_{PP} (r x r).
    Iv Lc[kFN][kFN]{};
};

static bool finish_interval(Fact& f) {
    f.iv = false;
    int r = f.r;
    if (r == 0) {
        f.iv = true;
        return true;
    }
    Iv B[kFN][kFN];
    for (int i = 0; i < r; ++i)
        for (int j = 0; j < r; ++j) B[i][j] = iv_int(f.A[f.perm[i]][f.perm[j]]);
    for (int i = 0; i < r; ++i) {
        Iv s = B[i][i];
        for (int k = 0; k < i; ++k) s = iv_sub(s, iv_mul(f.Lc[i][k], f.Lc[i][k]));
        if (!s.ok || !(s.lo() > 0.0)) return true;
        f.Lc[i][i] = iv_sqrt(s);
        if (!f.Lc[i][i].ok || !(f.Lc[i][i].lo() > 0.0)) return true;
        for (int j = i + 1; j < r; ++j) {
            Iv t = B[j][i];
            for (int k = 0; k < i; ++k) t = iv_sub(t, iv_mul(f.Lc[j][k], f.Lc[i][k]));
            f.Lc[j][i] = iv_div(t, f.Lc[i][i]);
            if (!f.Lc[j][i].ok) return true;
        }
    }
    f.iv = true;
    return true;
}

// Certified full-rank PD fast path using outward-rounded interval Cholesky directly.
// Soundness: under FE_UPWARD, if every diagonal radicand s.lo() > 0 and L[i][i].lo() > 0,
// then the exact real Cholesky factor L lies in [L] with all L_ii > 0, rigorously certifying
// that Ain is strictly positive definite (psd=true, exact r=n, nf=0, ker_exact_ok=true).
// Any singular, indefinite, or ill-conditioned matrix returns false and falls back to Bareiss.
static bool try_interval_cholesky_pd(const int* Ain, int stride, int n, Fact& f) {
    if (n <= 0 || n > kFN) return false;
    for (int i = 0; i < n; ++i) {
        Iv s = iv_int(Ain[i * stride + i]);
        for (int k = 0; k < i; ++k) s = iv_sub(s, iv_mul(f.Lc[i][k], f.Lc[i][k]));
        if (!s.ok || !(s.lo() > 0.0)) return false;
        f.Lc[i][i] = iv_sqrt(s);
        if (!f.Lc[i][i].ok || !(f.Lc[i][i].lo() > 0.0)) return false;
        for (int j = i + 1; j < n; ++j) {
            Iv t = iv_int(Ain[j * stride + i]);
            for (int k = 0; k < i; ++k) t = iv_sub(t, iv_mul(f.Lc[j][k], f.Lc[i][k]));
            f.Lc[j][i] = iv_div(t, f.Lc[i][i]);
            if (!f.Lc[j][i].ok) return false;
        }
    }
    f.n = n;
    f.r = n;
    f.nf = 0;
    f.psd = true;
    f.overflow = false;
    f.ker_exact_ok = true;
    f.iv = true;
    for (int i = 0; i < n; ++i) f.perm[i] = i;
    return true;
}

static void verify_exact_kernel(Fact& f) {
    int r = f.r;
    int n = f.n;
    for (int fi = 0; fi < f.nf; ++fi) {
        if (f.K_diag[fi] <= 0) die("kernel K_diag <= 0");
        int fcol = f.perm[r + fi];
        for (int i = 0; i < n; ++i) {
            i128 sum = static_cast<i128>(f.A[i][fcol]) * f.K_diag[fi];
            for (int j = 0; j < r; ++j)
                sum += static_cast<i128>(f.A[i][f.perm[j]]) * f.K_piv[fi][j];
            if (sum != 0) die("exact integer kernel verification M*k != 0");
        }
    }
    f.ker_exact_ok = true;
}

static void build_exact_kernel_big(Fact& f, const std::vector<std::vector<Big>>& U) {
    f.ker_exact_ok = false;
    if (!f.psd) return;
    if (f.nf == 0 || f.r == 0) {
        f.ker_exact_ok = true;
        return;
    }
    static constexpr int64_t kKerLim = (1LL << 60);
    int r = f.r;
    const Big& Db = U[r - 1][r - 1];
    if (Db.sgn <= 0) die("BigInt Bareiss D <= 0 in build_exact_kernel_big");
    for (int fi = 0; fi < f.nf; ++fi) {
        int fc = r + fi;
        std::vector<Big> wb(r);
        wb[r - 1] = U[r - 1][fc];
        for (int k = r - 2; k >= 0; --k) {
            Big acc = big_mul(Db, U[k][fc]);
            for (int j = k + 1; j < r; ++j) acc = big_sub(acc, big_mul(U[k][j], wb[j]));
            Big q, rem;
            big_divmod(acc, U[k][k], q, rem);
            if (rem.sgn != 0) die("BigInt kernel backsub rem != 0");
            wb[k] = std::move(q);
        }
        Big g = Db;
        for (int j = 0; j < r; ++j) g = big_gcd(g, wb[j]);
        Big dfb, rem;
        big_divmod(Db, g, dfb, rem);
        if (rem.sgn != 0) die("BigInt kernel gcd div D rem != 0");
        int64_t df64 = 0;
        if (!big_to_i64_bounded(dfb, kKerLim, df64) || df64 <= 0) return;
        f.K_diag[fi] = df64;
        for (int j = 0; j < r; ++j) {
            Big qj, rj;
            big_divmod(wb[j], g, qj, rj);
            if (rj.sgn != 0) die("BigInt kernel gcd div w rem != 0");
            int64_t v64 = 0;
            if (!big_to_i64_bounded(big_neg(qj), kKerLim, v64)) return;
            f.K_piv[fi][j] = v64;
        }
    }
    verify_exact_kernel(f);
}

static int parent_factor_big(const int* Ain, int stride, int n, Fact& f) {
    ++g_fallback_bigint;
    f = Fact{};
    f.n = n;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) f.A[i][j] = Ain[i * stride + j];
    std::vector<std::vector<Big>> A(n, std::vector<Big>(n));
    std::vector<std::vector<Big>> U(n, std::vector<Big>(n));
    int orig[kFN];
    for (int i = 0; i < n; ++i) {
        orig[i] = i;
        for (int j = 0; j < n; ++j) A[i][j] = Big::from_i64(f.A[i][j]);
    }
    auto store = [&](int rank, bool psd) {
        f.psd = psd;
        f.r = rank;
        f.nf = psd ? n - rank : 0;
        for (int t = 0; t < n; ++t) f.perm[t] = orig[t];
        if (psd) {
            build_exact_kernel_big(f, U);
            finish_interval(f);
        }
    };
    Big prev = Big::from_i64(1);
    int rank = 0;
    for (int k = 0; k < n; ++k) {
        int p = k;
        for (int i = k + 1; i < n; ++i)
            if (big_cmp(A[i][i], A[p][p]) > 0) p = i;
        if (p != k) {
            for (int j = 0; j < n; ++j) std::swap(A[k][j], A[p][j]);
            for (int i = 0; i < n; ++i) std::swap(A[i][k], A[i][p]);
            for (int m = 0; m < k; ++m) std::swap(U[m][k], U[m][p]);
            std::swap(orig[k], orig[p]);
        }
        Big piv = A[k][k];
        int pb = piv.bits();
        if (pb > g_max_bits) g_max_bits = pb;
        if (piv.sgn < 0) {
            store(rank, false);
            return 0;
        }
        if (piv.sgn == 0) {
            for (int i = k; i < n; ++i)
                for (int j = k; j < n; ++j)
                    if (A[i][j].sgn != 0) {
                        store(rank, false);
                        return 0;
                    }
            store(rank, true);
            return 1;
        }
        for (int j = k; j < n; ++j) U[k][j] = A[k][j];
        ++rank;
        if (k + 1 == n) {
            store(rank, true);
            return 1;
        }
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j <= i; ++j) {
                Big num = big_sub(big_mul(piv, A[i][j]), big_mul(A[i][k], A[k][j]));
                Big q, r;
                big_divmod(num, prev, q, r);
                if (r.sgn != 0) die("BigInt parent Bareiss rem != 0");
                A[i][j] = q;
                A[j][i] = q;
            }
        }
        prev = piv;
    }
    store(rank, true);
    return 1;
}

static void build_exact_kernel(Fact& f, const i128 U[kFN][kFN]) {
    f.ker_exact_ok = false;
    if (!f.psd) return;
    if (f.nf == 0 || f.r == 0) {
        f.ker_exact_ok = true;
        return;
    }
    static constexpr int64_t kKerLim = (1LL << 60);
    int r = f.r;
    i128 D = U[r - 1][r - 1];
    if (D <= 0) die("Bareiss D <= 0 in build_exact_kernel");

    for (int fi = 0; fi < f.nf; ++fi) {
        int fc = r + fi;
        i128 w[kFN];
        bool ok128 = true;
        w[r - 1] = U[r - 1][fc];
        for (int k = r - 2; k >= 0; --k) {
            i128 acc;
            if (!mul_i(D, U[k][fc], acc)) {
                ok128 = false;
                break;
            }
            for (int j = k + 1; j < r; ++j) {
                i128 prod, next_acc;
                if (!mul_i(U[k][j], w[j], prod) || !add_i(acc, -prod, next_acc)) {
                    ok128 = false;
                    break;
                }
                acc = next_acc;
            }
            if (!ok128) break;
            if (acc % U[k][k] != 0) die("Bareiss kernel backsub rem != 0");
            w[k] = acc / U[k][k];
        }
        if (ok128) {
            i128 g = D;
            for (int j = 0; j < r; ++j) g = igcd(g, w[j]);
            i128 df = D / g;
            if (df <= 0 || df > kKerLim) return;
            f.K_diag[fi] = static_cast<int64_t>(df);
            for (int j = 0; j < r; ++j) {
                i128 vj = -(w[j] / g);
                if (vj > kKerLim || vj < -kKerLim) return;
                f.K_piv[fi][j] = static_cast<int64_t>(vj);
            }
        } else {
            Big Db = Big::from_i128(D);
            std::vector<Big> wb(r);
            wb[r - 1] = Big::from_i128(U[r - 1][fc]);
            for (int k = r - 2; k >= 0; --k) {
                Big acc = big_mul(Db, Big::from_i128(U[k][fc]));
                for (int j = k + 1; j < r; ++j)
                    acc = big_sub(acc, big_mul(Big::from_i128(U[k][j]), wb[j]));
                Big q, rem;
                big_divmod(acc, Big::from_i128(U[k][k]), q, rem);
                if (rem.sgn != 0) die("BigInt kernel backsub rem != 0");
                wb[k] = std::move(q);
            }
            Big g = Db;
            for (int j = 0; j < r; ++j) g = big_gcd(g, wb[j]);
            Big dfb, rem;
            big_divmod(Db, g, dfb, rem);
            if (rem.sgn != 0) die("BigInt kernel gcd div D rem != 0");
            int64_t df64 = 0;
            if (!big_to_i64_bounded(dfb, kKerLim, df64) || df64 <= 0) return;
            f.K_diag[fi] = df64;
            for (int j = 0; j < r; ++j) {
                Big qj, rj;
                big_divmod(wb[j], g, qj, rj);
                if (rj.sgn != 0) die("BigInt kernel gcd div w rem != 0");
                int64_t v64 = 0;
                if (!big_to_i64_bounded(big_neg(qj), kKerLim, v64)) return;
                f.K_piv[fi][j] = v64;
            }
        }
    }

    verify_exact_kernel(f);
}

// Exact PSD factor of a parent block: fraction-free Bareiss for the pivot
// order and upper-triangular rows U, exact integer kernel basis K, then
// outward-rounded interval Cholesky of M_{PP}. Falls back to BigInt once per
// parent if __int128 overflows (avoiding per-child BigInt fallbacks).
static int parent_factor(const int* Ain, int stride, int n, Fact& f) {
    f = Fact{};
    f.n = n;
    if (n < 0 || n > kFN) {
        f.overflow = true;
        return -1;
    }
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) f.A[i][j] = Ain[i * stride + j];
    i128 A[kFN][kFN];
    i128 U[kFN][kFN]{};
    int orig[kFN];
    for (int i = 0; i < n; ++i) {
        orig[i] = i;
        for (int j = 0; j < n; ++j) A[i][j] = f.A[i][j];
    }
    auto store = [&](int rank, bool psd) {
        f.psd = psd;
        f.r = rank;
        f.nf = psd ? n - rank : 0;
        for (int t = 0; t < n; ++t) f.perm[t] = orig[t];
        if (psd) {
            build_exact_kernel(f, U);
            finish_interval(f);
        }
    };
    i128 prev = 1;
    int rank = 0;
    for (int k = 0; k < n; ++k) {
        int p = k;
        for (int i = k + 1; i < n; ++i)
            if (A[i][i] > A[p][p]) p = i;
        if (p != k) {
            for (int j = 0; j < n; ++j) std::swap(A[k][j], A[p][j]);
            for (int i = 0; i < n; ++i) std::swap(A[i][k], A[i][p]);
            for (int m = 0; m < k; ++m) std::swap(U[m][k], U[m][p]);
            std::swap(orig[k], orig[p]);
        }
        i128 piv = A[k][k];
        int pb = bits128(piv);
        if (pb > g_max_bits) g_max_bits = pb;
        if (piv < 0) {
            store(rank, false);
            return 0;
        }
        if (piv == 0) {
            for (int i = k; i < n; ++i)
                for (int j = k; j < n; ++j)
                    if (A[i][j] != 0) {
                        store(rank, false);
                        return 0;
                    }
            store(rank, true);
            return 1;
        }
        for (int j = k; j < n; ++j) U[k][j] = A[k][j];
        ++rank;
        if (k + 1 == n) {
            store(rank, true);
            return 1;
        }
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j <= i; ++j) {
                i128 upd;
                if (!elim_ff(piv, A[i][j], A[i][k], A[k][j], prev, upd)) {
                    return parent_factor_big(Ain, stride, n, f);
                }
                A[i][j] = upd;
                A[j][i] = upd;
            }
        }
        prev = piv;
    }
    store(rank, true);
    return 1;
}

// Certified PD-pivot bordering decision using exact integer kernel K + outward intervals.
// Returns: 1 certified accept, 0 certified reject, -1 fallback to exact Bareiss.
// why: 1 schur, 2 rank, 3 free (exact kernel), 4 fast-accept.
static int decide_iv(const Fact& f, const int* c, int delta, int rmax, int& why) {
    why = 0;
    if (!f.psd) return -1;
    // Exact r_P = 0 handling (M_p|_I == 0):
    if (f.r == 0) {
        for (int i = 0; i < f.n; ++i) {
            if (c[i] != 0) {
                why = 3;
                return 0;
            }
        }
        if (delta < 0) {
            why = 1;
            return 0;
        }
        if (delta == 0) {
            why = 4;
            return 1;
        }
        if (1 <= rmax) {
            why = 4;
            return 1;
        }
        why = 2;
        return 0;
    }
    // Step 1: exact integer kernel check K^T c == 0 when |F| > 0 && ker_exact_ok.
    if (f.nf > 0 && f.ker_exact_ok) {
        for (int fi = 0; fi < f.nf; ++fi) {
            i128 dot = static_cast<i128>(f.K_diag[fi]) * c[f.perm[f.r + fi]];
            for (int j = 0; j < f.r; ++j)
                dot += static_cast<i128>(f.K_piv[fi][j]) * c[f.perm[j]];
            if (dot != 0) {
                why = 3;
                return 0;
            }
        }
    }
    if (!f.iv) return -1;
    // Step 2: outward-rounded interval forward-solve [L][y] = c_P and Schur [s].
    int r = f.r;
    Iv y[kFN];
    for (int i = 0; i < r; ++i) {
        Iv s = iv_int(c[f.perm[i]]);
        for (int k = 0; k < i; ++k) s = iv_sub(s, iv_mul(f.Lc[i][k], y[k]));
        y[i] = iv_div(s, f.Lc[i][i]);
        if (!y[i].ok) return -1;
    }
    Iv sch = iv_int(delta);
    for (int i = 0; i < r; ++i) sch = iv_sub(sch, iv_mul(y[i], y[i]));
    if (!sch.ok) return -1;
    // Step 3: certified reject on negative Schur complement.
    if (sch.hi < 0.0) {
        why = 1;
        return 0;
    }
    // Step 4: certified rank-exceeded reject or certified fast-accept when s_lo > 0.
    if (sch.lo() > 0.0) {
        if (r >= rmax) {
            why = 2;
            return 0;
        }
        if (f.nf == 0 || f.ker_exact_ok) {
            why = 4;
            return 1;
        }
    }
    return -1;
}

static void border_self_test() {
    require_round(FE_UPWARD, "border");
    uint64_t rng = 99;
    auto nxt = [&]() {
        rng = rng * 6364136223846793005ULL + 1;
        return static_cast<int>((rng >> 33) % 7) - 3;
    };
    int bad = 0;
    int fast_acc_rankdef = 0;
    int free_rej_rankdef = 0;
    // Random PSD matrices (including explicitly rank-deficient Gram matrices V^T V).
    for (int t = 0; t < 200; ++t) {
        int n = 3 + (t % 5);
        int r_gen = 1 + (t % (n - 1));
        int V[8][8] = {};
        for (int i = 0; i < r_gen; ++i)
            for (int j = 0; j < n; ++j) V[i][j] = nxt();
        int A[8 * 8] = {};
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                int s = 0;
                for (int k = 0; k < r_gen; ++k) s += V[k][i] * V[k][j];
                A[i * 8 + j] = s;
            }
        Fact f;
        int rc = parent_factor(A, 8, n, f);
        if (rc != 1 || !f.psd || !f.ker_exact_ok) die("rankdef Gram parent_factor failed");
        for (int mode = 0; mode < 2; ++mode) {
            int c[8] = {};
            if (mode == 0) {
                // Column in col(A) = A * u.
                int u[8];
                for (int i = 0; i < n; ++i) u[i] = nxt();
                for (int i = 0; i < n; ++i) {
                    int s = 0;
                    for (int j = 0; j < n; ++j) s += A[i * 8 + j] * u[j];
                    c[i] = s;
                }
            } else {
                for (int i = 0; i < n; ++i) c[i] = nxt();
            }
            int delta = (mode == 0) ? 500 : 10;
            int rmax = f.r + 1;
            int B[9 * 9] = {};
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j) B[i * (n + 1) + j] = A[i * 8 + j];
            for (int i = 0; i < n; ++i) B[i * (n + 1) + n] = B[n * (n + 1) + i] = c[i];
            B[n * (n + 1) + n] = delta;
            bool exact_ok = psd_weak(B, n + 1, n + 1, rmax);
            int why = 0;
            int iv = decide_iv(f, c, delta, rmax, why);
            if (iv == 0 && exact_ok) ++bad;
            if (iv == 1 && !exact_ok) ++bad;
            if (f.nf > 0 && iv == 1 && why == 4) ++fast_acc_rankdef;
            if (f.nf > 0 && iv == 0 && why == 3) ++free_rej_rankdef;
        }
    }
    if (bad) die("border self-test mismatches " + std::to_string(bad));
    if (fast_acc_rankdef == 0) die("rank-deficient fast-accept never fired in self-test");
    if (free_rej_rankdef == 0) die("rank-deficient exact kernel reject never fired in self-test");

    // Spec examples: I14 -> I15, schur 0, r_P == 0.
    int eye[15 * 15] = {};
    for (int i = 0; i < 14; ++i) eye[i * 15 + i] = 1;
    Fact fe;
    if (parent_factor(eye, 15, 14, fe) != 1 || !fe.psd || fe.r != 14) die("I14 factor");
    int c[15] = {};
    int why = 0;
    int iv = decide_iv(fe, c, 1, 15, why);
    if (iv != 1 || why != 4) die("I15 border should be a certified interval accept");
    int b2[4] = {1, 1, 1, 1};
    Fact fb;
    if (parent_factor(b2, 2, 1, fb) != 1) die("boundary factor");
    int cb[1] = {1};
    iv = decide_iv(fb, cb, 1, 2, why);
    if (iv != -1) die("schur 0 must not be an interval decision");
    int zmat[4] = {0, 0, 0, 0};
    Fact fz;
    if (parent_factor(zmat, 2, 2, fz) != 1 || fz.r != 0) die("zero factor");
    int cz0[2] = {0, 0}, cz1[2] = {0, 1};
    if (decide_iv(fz, cz1, 1, 1, why) != 0 || why != 3) die("r0 nonzero col");
    if (decide_iv(fz, cz0, 0, 0, why) != 1 || why != 4) die("r0 zero delta");
    if (decide_iv(fz, cz0, 1, 0, why) != 0 || why != 2) die("r0 rank exceeded");
    // Certified interval Cholesky PD fast-path self-test:
    Fact fpd;
    if (!try_interval_cholesky_pd(eye, 15, 14, fpd) || !fpd.psd || fpd.r != 14 || fpd.nf != 0)
        die("try_interval_cholesky_pd failed on I14");
    if (decide_iv(fpd, c, 1, 15, why) != 1 || why != 4)
        die("try_interval_cholesky_pd I15 border failed");
    if (try_interval_cholesky_pd(b2, 2, 2, fpd))
        die("try_interval_cholesky_pd must reject singular matrix");
    if (try_interval_cholesky_pd(zmat, 2, 2, fpd))
        die("try_interval_cholesky_pd must reject zero matrix");
    int ind2[4] = {1, 0, 0, -1};
    if (try_interval_cholesky_pd(ind2, 2, 2, fpd))
        die("try_interval_cholesky_pd must reject indefinite matrix");
}

// ---------------------------------------------------------------- geometry
template <int M>
struct Geo {
    static constexpr int NB = M * (M - 1) / 2;
    static constexpr int ORB = NB * 2;
    static constexpr int PER = 2 * (M - 1);
    static int E[M][ORB], GV[M][ORB], MQ[ORB][ORB], GM[ORB][ORB];
    static int EDGE[ORB][2], ONL[M][ORB], NONL[M];
    static int C[4][ORB][ORB], COEFF[4], LAM[4], RMAX[4], KIND[4];
    static int ready;
    static int isqrt(int n) {
        int r = 0;
        while ((r + 1) * (r + 1) <= n) ++r;
        return r;
    }
    static int64_t ggcd(int64_t a, int64_t b) {
        if (a < 0) a = -a;
        if (b < 0) b = -b;
        while (b) {
            int64_t t = a % b;
            a = b;
            b = t;
        }
        return a ? a : 1;
    }
    static void init() {
        if (ready) return;
        std::memset(E, 0, sizeof E);
        std::memset(GV, 0, sizeof GV);
        int c = 0;
        for (int i = 0; i < M; ++i)
            for (int j = i + 1; j < M; ++j, ++c) {
                int op = 2 * c, om = op + 1;
                E[i][op] = E[j][op] = E[i][om] = E[j][om] = 1;
                GV[i][op] = 1;
                GV[j][op] = 1;
                GV[i][om] = 1;
                GV[j][om] = -1;
                EDGE[op][0] = EDGE[om][0] = i;
                EDGE[op][1] = EDGE[om][1] = j;
            }
        if (c != NB) die("base count");
        for (int a = 0; a < ORB; ++a)
            for (int b = 0; b < ORB; ++b) {
                int mq = 0, g = 0;
                for (int e = 0; e < M; ++e) {
                    mq += E[e][a] * E[e][b];
                    g += GV[e][a] * GV[e][b];
                }
                MQ[a][b] = mq;
                GM[a][b] = g;
            }
        for (int e = 0; e < M; ++e) {
            NONL[e] = 0;
            for (int o = 0; o < ORB; ++o)
                if (E[e][o]) ONL[e][NONL[e]++] = o;
            if (NONL[e] != PER) die("line size");
        }
        int disc = 8 * M - 7;
        int sq = isqrt(disc);
        if (sq * sq != disc) die("discriminant");
        int r = (-1 + sq) / 2;
        int s = (-1 - sq) / 2;
        int D = 2 * (M - 1);
        if (D % r || D % (-s)) die("D divisibility");
        int coeffS[2] = {-(D / r), D / (-s)};
        int lamS[2] = {D * (r - s) / r, D * (r - s) / (-s)};
        // Projector storage: 0=sS, 1=sQ, 2=rS, 3=rQ.
        for (int a = 0; a < ORB; ++a)
            for (int b = 0; b < ORB; ++b) {
                int cs = ((a == b) ? D : 0) - GM[a][b];
                C[0][a][b] = cs;
                C[2][a][b] = cs;
            }
        COEFF[0] = coeffS[0];
        LAM[0] = lamS[0];
        KIND[0] = 0;
        COEFF[2] = coeffS[1];
        LAM[2] = lamS[1];
        KIND[2] = 0;
        auto qcoeff = [&](int which, int64_t& alpha, int64_t& beta, int64_t& gamma, int64_t& delta,
                          int64_t& lam) {
            if (M == 2) {
                alpha = beta = gamma = delta = 0;
                lam = 1;
                return;
            }
            struct R {
                int64_t n, d;
            };
            auto mk = [&](int64_t n, int64_t d) {
                if (d < 0) {
                    n = -n;
                    d = -d;
                }
                int64_t g = ggcd(n, d);
                return R{n / g, d / g};
            };
            auto add = [&](R a, R b) { return mk(a.n * b.d + b.n * a.d, a.d * b.d); };
            auto mul = [&](R a, R b) { return mk(a.n * b.n, a.d * b.d); };
            auto neg = [&](R a) { return R{-a.n, a.d}; };
            int64_t den = 2 * (M - 2);
            R dlt, gam, lm, alp;
            if (which == 0) {
                dlt = mk(-den, 1);
                gam = mul(dlt, mk(r + 2, den));
                lm = mul(dlt, mk(s - r, 1));
                alp = mul(neg(dlt), mk(r, 1));
            } else {
                dlt = mk(den, 1);
                gam = mul(dlt, mk(s + 2, den));
                lm = mul(dlt, mk(r - s, 1));
                alp = mul(neg(dlt), mk(s, 1));
            }
            R inner = add(alp, add(mul(mk(4 * (M - 1), 1), gam), mul(dlt, mk(D, 1))));
            R bet = neg(mul(inner, mk(1, ORB)));
            R cs[5] = {alp, bet, gam, dlt, lm};
            int64_t den_l = 1;
            for (R cv : cs) den_l = den_l / ggcd(den_l, cv.d) * cv.d;
            int64_t iv[5];
            int64_t g = 0;
            for (int i = 0; i < 5; ++i) {
                iv[i] = cs[i].n * (den_l / cs[i].d);
                g = ggcd(g, iv[i]);
            }
            if (g == 0) die("q projector");
            for (int i = 0; i < 5; ++i) iv[i] /= g;
            if (iv[4] < 0)
                for (int i = 0; i < 5; ++i) iv[i] = -iv[i];
            alpha = iv[0];
            beta = iv[1];
            gamma = iv[2];
            delta = iv[3];
            lam = iv[4];
        };
        for (int which = 0; which < 2; ++which) {
            int64_t al, be, ga, de, lm;
            qcoeff(which, al, be, ga, de, lm);
            int slot = which == 0 ? 1 : 3;
            for (int a = 0; a < ORB; ++a)
                for (int b = 0; b < ORB; ++b)
                    C[slot][a][b] = static_cast<int>((a == b ? al : 0) + be + ga * MQ[a][b]);
            COEFF[slot] = static_cast<int>(de);
            LAM[slot] = static_cast<int>(lm);
            KIND[slot] = 1;
        }
        for (int p = 0; p < 4; ++p) {
            int64_t tr = 0;
            for (int a = 0; a < ORB; ++a) tr += C[p][a][a];
            if (LAM[p] == 0 || tr % LAM[p]) die("rmax");
            RMAX[p] = static_cast<int>(tr / LAM[p]);
        }
        if constexpr (M == 7) {
            if (MQ[0][1] != 2 || MQ[0][2] != 1 || GM[0][0] != 2 || C[0][0][0] != 10) die("m7 geom");
            if (COEFF[0] != -4 || LAM[0] != 28 || RMAX[0] != 15) die("sS");
            if (COEFF[1] != -2 || LAM[1] != 14 || RMAX[1] != 15) die("sQ");
            if (COEFF[2] != 3 || LAM[2] != 21 || RMAX[2] != 20) die("rS");
            if (COEFF[3] != 15 || LAM[3] != 105 || RMAX[3] != 20) die("rQ");
        }
        if constexpr (M == 11) {
            if (COEFF[0] != -5 || LAM[0] != 45 || RMAX[0] != 44) die("m11 sS");
            if (COEFF[1] != -15 || LAM[1] != 135 || RMAX[1] != 44) die("m11 sQ");
            if (COEFF[2] != 4 || LAM[2] != 36 || RMAX[2] != 55) die("m11 rS");
            if (COEFF[3] != 6 || LAM[3] != 54 || RMAX[3] != 55) die("m11 rQ");
        }
        if constexpr (M == 2) {
            if (RMAX[0] != 0 || RMAX[1] != 0 || COEFF[1] != 0) die("m2");
        }
        ready = 1;
    }
};
template <int M>
int Geo<M>::E[M][Geo<M>::ORB];
template <int M>
int Geo<M>::GV[M][Geo<M>::ORB];
template <int M>
int Geo<M>::MQ[Geo<M>::ORB][Geo<M>::ORB];
template <int M>
int Geo<M>::GM[Geo<M>::ORB][Geo<M>::ORB];
template <int M>
int Geo<M>::EDGE[Geo<M>::ORB][2];
template <int M>
int Geo<M>::ONL[M][Geo<M>::ORB];
template <int M>
int Geo<M>::NONL[M];
template <int M>
int Geo<M>::C[4][Geo<M>::ORB][Geo<M>::ORB];
template <int M>
int Geo<M>::COEFF[4];
template <int M>
int Geo<M>::LAM[4];
template <int M>
int Geo<M>::RMAX[4];
template <int M>
int Geo<M>::KIND[4];
template <int M>
int Geo<M>::ready = 0;

// ---------------------------------------------------------------- F7 incremental
struct F7 {
    int n = 0, np = 0, det = 1, rank = 0;
    int8_t idx[kCap]{};
    int8_t Mm[kCap][kCap]{};
    int8_t piv[kCap]{};
    int8_t inv[kCap][kCap]{};
};

static bool leg_gate(F7& f, bool leg, int cap) {
    if (leg && f.rank == cap && !is_qr(f.det)) return false;
    if (leg && f.rank > cap) return false;
    return true;
}

static bool f7_extend(const F7& in, const int* col, int diag, int cap, bool leg, F7& out) {
    if (in.n >= kCap) die("f7 index cap");
    int r = in.rank;
    int cP[kCap], v[kCap];
    for (int a = 0; a < r; ++a) cP[a] = mod7(col[in.piv[a]]);
    for (int a = 0; a < r; ++a) {
        int s = 0;
        for (int b = 0; b < r; ++b) s += in.inv[a][b] * cP[b];
        v[a] = mod7(s);
    }
    int schur = mod7(diag);
    for (int a = 0; a < r; ++a) schur = mod7(schur - cP[a] * v[a]);
    int bad_f = -1, bad_d = 0;
    for (int i = 0; i < in.n; ++i) {
        bool isp = false;
        for (int a = 0; a < r; ++a)
            if (in.piv[a] == i) {
                isp = true;
                break;
            }
        if (isp) continue;
        int dot = 0;
        for (int a = 0; a < r; ++a) dot += in.Mm[i][in.piv[a]] * v[a];
        int d = mod7(col[i] - dot);
        if (d && bad_f < 0) {
            bad_f = i;
            bad_d = d;
        }
    }
    int nr = r + (bad_f >= 0 ? 2 : (schur == 0 ? 0 : 1));
    if (nr > cap) return false;
    out = in;
    int np0 = in.n;
    for (int i = 0; i < np0; ++i) {
        int8_t cv = static_cast<int8_t>(mod7(col[i]));
        out.Mm[i][np0] = cv;
        out.Mm[np0][i] = cv;
    }
    out.Mm[np0][np0] = static_cast<int8_t>(mod7(diag));
    out.n = np0 + 1;
    out.idx[np0] = static_cast<int8_t>(np0);
    if (bad_f < 0 && schur == 0) {
        out.rank = r;
        return leg_gate(out, leg, cap);
    }
    if (bad_f < 0) {
        int sinv = kInv7[schur];
        for (int a = 0; a < r; ++a)
            for (int b = 0; b < r; ++b)
                out.inv[a][b] = static_cast<int8_t>(mod7(in.inv[a][b] + sinv * v[a] * v[b]));
        for (int a = 0; a < r; ++a) {
            int8_t iv = static_cast<int8_t>(mod7(-sinv * v[a]));
            out.inv[a][r] = out.inv[r][a] = iv;
        }
        out.inv[r][r] = static_cast<int8_t>(sinv);
        out.piv[in.np] = static_cast<int8_t>(np0);
        out.np = in.np + 1;
        out.det = mod7(in.det * schur);
        out.rank = r + 1;
        return leg_gate(out, leg, cap);
    }
    int d = bad_d;
    int detS = mod7(-d * d);
    if (detS == 0) return false;
    int inv_det = kInv7[detS];
    int s00 = mod7(inv_det * schur);
    int s01 = mod7(-inv_det * d);
    int Cf[kCap], W0[kCap], W1[kCap];
    for (int a = 0; a < r; ++a) Cf[a] = mod7(in.Mm[in.piv[a]][bad_f]);
    for (int a = 0; a < r; ++a) {
        int s = 0;
        for (int b = 0; b < r; ++b) s += in.inv[a][b] * Cf[b];
        W0[a] = mod7(s);
        W1[a] = v[a];
    }
    for (int a = 0; a < r; ++a)
        for (int b = 0; b < r; ++b) {
            int ub0 = mod7(s00 * W0[b] + s01 * W1[b]);
            int ub1 = mod7(s01 * W0[b]);
            out.inv[a][b] = static_cast<int8_t>(mod7(in.inv[a][b] + W0[a] * ub0 + W1[a] * ub1));
        }
    for (int a = 0; a < r; ++a) {
        int ub0 = mod7(s00 * W0[a] + s01 * W1[a]);
        int ub1 = mod7(s01 * W0[a]);
        out.inv[a][r] = out.inv[r][a] = static_cast<int8_t>(mod7(-ub0));
        out.inv[a][r + 1] = out.inv[r + 1][a] = static_cast<int8_t>(mod7(-ub1));
    }
    out.inv[r][r] = static_cast<int8_t>(s00);
    out.inv[r][r + 1] = out.inv[r + 1][r] = static_cast<int8_t>(s01);
    out.inv[r + 1][r + 1] = 0;
    out.piv[in.np] = static_cast<int8_t>(bad_f);
    out.piv[in.np + 1] = static_cast<int8_t>(np0);
    out.np = in.np + 2;
    out.det = mod7(in.det * detS);
    out.rank = r + 2;
    return leg_gate(out, leg, cap);
}

static int rank_f7(const int M_in[kFN][kFN], int m) {
    int A[kFN][kFN];
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j) A[i][j] = mod7(M_in[i][j]);
    int rk = 0;
    for (int col = 0; col < m && rk < m; ++col) {
        int piv = -1;
        for (int row = rk; row < m; ++row)
            if (A[row][col] != 0) {
                piv = row;
                break;
            }
        if (piv < 0) continue;
        if (piv != rk)
            for (int j = col; j < m; ++j) std::swap(A[rk][j], A[piv][j]);
        int inv_p = kInv7[A[rk][col]];
        for (int row = rk + 1; row < m; ++row) {
            if (A[row][col] == 0) continue;
            int fac = mod7(A[row][col] * inv_p);
            for (int j = col; j < m; ++j) A[row][j] = mod7(A[row][j] - fac * A[rk][j]);
        }
        ++rk;
    }
    return rk;
}

static bool r13_raw(const int* A, int n) {
    F7 f;
    for (int i = 0; i < n; ++i) {
        int col[kCap];
        for (int j = 0; j < i; ++j) col[j] = mod7(A[i * n + j]);
        F7 nxt;
        if (!f7_extend(f, col, mod7(A[i * n + i]), 1000000000, false, nxt)) return false;
        f = nxt;
    }
    if (f.rank > kR13) return false;
    if (f.rank == kR13 && !is_qr(f.det)) return false;
    return true;
}

static void f7_self_test() {
    int A[14 * 14] = {};
    for (int i = 0; i < 12; ++i) A[i * 14 + i] = 1;
    if (!r13_raw(A, 14)) die("rank12");
    for (int i = 0; i < 13; ++i) A[i * 14 + i] = 1;
    if (!r13_raw(A, 14)) die("rank13 qr");
    A[12 * 14 + 12] = 3;
    if (r13_raw(A, 14)) die("rank13 nqr");
    for (int i = 0; i < 14; ++i)
        for (int j = 0; j < 14; ++j) A[i * 14 + j] = (i == j);
    if (r13_raw(A, 14)) die("rank14");
    std::memset(A, 0, sizeof A);
    for (int i = 0; i < 12; ++i) A[i * 14 + i] = 1;
    A[12 * 14 + 13] = A[13 * 14 + 12] = 1;
    if (r13_raw(A, 14)) die("jump");
}

// ---------------------------------------------------------------- Exact 7-adic Leg49 + Rank2_49 + Val7_Odd
struct Mod49State {
    bool active = false;
    bool has343 = false;
    int r = 0;
    int k = 0;
    int P[kFN]{};
    int F[kFN]{};
    int X1[16][16]{};       // B_PP^{-1} mod 49
    int X2[16][16]{};       // B_PP^{-1} mod 343 (strictly when r == 13)
    int W49[kFN][16]{};     // B_FP * X1 mod 49
    int W343[kFN][16]{};    // B_FP * X2 mod 343 (strictly when r == 13)
    int S_F[kFN][kFN]{};    // (S_49 / 7) mod 7
    int S343[kFN][kFN]{};   // (B_FF - W343 * B_PF) mod 343
};

static void build_mod49_state(const F7& f7, const int* B, int stride, int n, Mod49State& ms) {
    ms = Mod49State{};
    int r = f7.rank;
    if (r != 12 && r != 13) return;
    int k = n - r;
    if (k < 0) return;
    ms.active = true;
    ms.r = r;
    ms.k = k;
    uint8_t is_p[kFN] = {};
    for (int a = 0; a < r; ++a) {
        ms.P[a] = f7.piv[a];
        is_p[ms.P[a]] = 1;
    }
    int fi = 0;
    for (int i = 0; i < n; ++i)
        if (!is_p[i]) ms.F[fi++] = i;
    if (fi != k) die("mod49 free count mismatch");

    // Extract B_PP and X0 = B_PP^{-1} mod 7.
    int Bpp[16][16]{}, X0[16][16]{};
    for (int a = 0; a < r; ++a)
        for (int b = 0; b < r; ++b) {
            Bpp[a][b] = B[ms.P[a] * stride + ms.P[b]];
            X0[a][b] = f7.inv[a][b];
        }

    // First Hensel step: X1 = X0 * (2I - Bpp * X0) mod 49.
    int R1[16][16]{};
    for (int a = 0; a < r; ++a)
        for (int b = 0; b < r; ++b) {
            int64_t s = 0;
            for (int c = 0; c < r; ++c) s += static_cast<int64_t>(Bpp[a][c]) * X0[c][b];
            R1[a][b] = mod49((a == b ? 2 : 0) - s);
        }
    for (int a = 0; a < r; ++a)
        for (int b = 0; b < r; ++b) {
            int64_t s = 0;
            for (int c = 0; c < r; ++c) s += static_cast<int64_t>(X0[a][c]) * R1[c][b];
            ms.X1[a][b] = mod49(s);
        }

    // W49 = B_FP * X1 mod 49, S49 = (B_FF - W49 * B_PF) mod 49, S_F = (S49 / 7) mod 7.
    for (int i = 0; i < k; ++i)
        for (int b = 0; b < r; ++b) {
            int64_t s = 0;
            for (int a = 0; a < r; ++a)
                s += static_cast<int64_t>(B[ms.F[i] * stride + ms.P[a]]) * ms.X1[a][b];
            ms.W49[i][b] = mod49(s);
        }
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < k; ++j) {
            int64_t s = B[ms.F[i] * stride + ms.F[j]];
            for (int b = 0; b < r; ++b)
                s -= static_cast<int64_t>(ms.W49[i][b]) * B[ms.P[b] * stride + ms.F[j]];
            int s49 = mod49(s);
            if (s49 % 7 != 0) die("mod49 S49 entry not divisible by 7");
            ms.S_F[i][j] = (s49 / 7) % 7;
        }

    // Second Hensel step STRICTLY when r == 13!
    if (r == 13) {
        ms.has343 = true;
        int R2[16][16]{};
        for (int a = 0; a < r; ++a)
            for (int b = 0; b < r; ++b) {
                int64_t s = 0;
                for (int c = 0; c < r; ++c) s += static_cast<int64_t>(Bpp[a][c]) * ms.X1[c][b];
                R2[a][b] = mod343((a == b ? 2 : 0) - s);
            }
        for (int a = 0; a < r; ++a)
            for (int b = 0; b < r; ++b) {
                int64_t s = 0;
                for (int c = 0; c < r; ++c) s += static_cast<int64_t>(ms.X1[a][c]) * R2[c][b];
                ms.X2[a][b] = mod343(s);
            }
        for (int i = 0; i < k; ++i)
            for (int b = 0; b < r; ++b) {
                int64_t s = 0;
                for (int a = 0; a < r; ++a)
                    s += static_cast<int64_t>(B[ms.F[i] * stride + ms.P[a]]) * ms.X2[a][b];
                ms.W343[i][b] = mod343(s);
            }
        for (int i = 0; i < k; ++i)
            for (int j = 0; j < k; ++j) {
                int64_t s = B[ms.F[i] * stride + ms.F[j]];
                for (int b = 0; b < r; ++b)
                    s -= static_cast<int64_t>(ms.W343[i][b]) * B[ms.P[b] * stride + ms.F[j]];
                ms.S343[i][j] = mod343(s);
            }
    }
}

// Returns: 0 = pass, 1 = reject Leg49/Rank2_49, 2 = reject Val7_Odd.
static int check_mod49_343_matrix(const Mod49State& ms, bool check_val7) {
    if (!ms.active) return 0;
    int k = ms.k;
    if (k >= 2) {
        for (int i = 0; i < k; ++i)
            for (int j = i + 1; j < k; ++j) {
                int d2 = mod7(ms.S_F[i][i] * ms.S_F[j][j] - ms.S_F[i][j] * ms.S_F[i][j]);
                if (d2 == 3 || d2 == 5 || d2 == 6) return 1;
            }
        if (k >= 3 && rank_f7(ms.S_F, k) > 2) return 1;
    }
    // Val7_Odd STRICTLY at r == 13!
    if (check_val7 && ms.has343 && ms.r == 13 && k >= 1) {
        for (int i = 0; i < k; ++i) {
            if (ms.S343[i][i] % 49 == 0 && ms.S343[i][i] != 0) return 2;
        }
        for (int i = 0; i < k; ++i)
            for (int j = i + 1; j < k; ++j) {
                int sii = ms.S_F[i][i], sij = ms.S_F[i][j], sjj = ms.S_F[j][j];
                int d2 = mod7(sii * sjj - sij * sij);
                if (d2 == 0 && !(sii == 0 && sij == 0 && sjj == 0)) {
                    int a, b;
                    if (sii != 0) {
                        a = mod7(-sij);
                        b = sii;
                    } else {
                        a = sjj;
                        b = mod7(-sij);
                    }
                    int64_t q = static_cast<int64_t>(a) * a * ms.S343[i][i] +
                                2LL * a * b * ms.S343[i][j] +
                                static_cast<int64_t>(b) * b * ms.S343[j][j];
                    int q343 = mod343(q);
                    if (q343 % 49 == 0 && q343 != 0) return 2;
                }
            }
    }
    return 0;
}

static bool raw_mod49_343(const int* B, int n, bool check_val7) {
    F7 f;
    for (int i = 0; i < n; ++i) {
        int col[kCap];
        for (int j = 0; j < i; ++j) col[j] = mod7(B[i * n + j]);
        F7 nxt;
        if (!f7_extend(f, col, mod7(B[i * n + i]), 1000000000, false, nxt)) return false;
        f = nxt;
    }
    if (f.rank != 12 && f.rank != 13) return true;
    Mod49State ms;
    build_mod49_state(f, B, n, n, ms);
    return check_mod49_343_matrix(ms, check_val7) == 0;
}

// Candidate row check (at r in {12, 13}, k >= 1).
// Returns: 0 = pass, 1 = reject Leg49/Rank2_49, 2 = reject Val7_Odd.
static int check_mod49_343_candidate(const Mod49State& ms, const int* c, int diag) {
    if (!ms.active || ms.k < 1) return 0;
    int r = ms.r;
    int k = ms.k;
    int cP[16], cF[kFN];
    for (int a = 0; a < r; ++a) cP[a] = c[ms.P[a]];
    for (int i = 0; i < k; ++i) cF[i] = c[ms.F[i]];

    if (ms.has343 && r == 13) {
        // Compute d343 = (diag - c_P^T X2 c_P) mod 343.
        int64_t quad = 0;
        for (int a = 0; a < r; ++a) {
            int64_t row_s = 0;
            for (int b = 0; b < r; ++b) row_s += static_cast<int64_t>(ms.X2[a][b]) * cP[b];
            quad += static_cast<int64_t>(cP[a]) * (row_s % 343);
        }
        int d343 = mod343(diag - quad);
        if (d343 % 7 != 0) return 0;  // already rejected by R13+Leg at r == 13
        if (d343 % 49 == 0 && d343 != 0) return 2;  // diagonal Val7_Odd

        int r343[kFN], s_xf[kFN];
        for (int i = 0; i < k; ++i) {
            int64_t s = cF[i];
            for (int b = 0; b < r; ++b) s -= static_cast<int64_t>(ms.W343[i][b]) * cP[b];
            r343[i] = mod343(s);
            if (r343[i] % 7 != 0) return 0;  // rank jump +2, already rejected
            s_xf[i] = ((r343[i] % 49) / 7) % 7;
        }
        int s_xx = ((d343 % 49) / 7) % 7;

        for (int i = 0; i < k; ++i) {
            int sii = ms.S_F[i][i];
            int sxf = s_xf[i];
            int d2 = mod7(sii * s_xx - sxf * sxf);
            if (d2 == 3 || d2 == 5 || d2 == 6) return 1;  // Leg49
            if (d2 == 0 && !(sii == 0 && sxf == 0 && s_xx == 0)) {
                int a, b;
                if (sii != 0) {
                    a = mod7(-sxf);
                    b = sii;
                } else {
                    a = s_xx;
                    b = mod7(-sxf);
                }
                int64_t q = static_cast<int64_t>(a) * a * ms.S343[i][i] +
                            2LL * a * b * r343[i] +
                            static_cast<int64_t>(b) * b * d343;
                int q343 = mod343(q);
                if (q343 % 49 == 0 && q343 != 0) return 2;  // degenerate 2x2 Val7_Odd
            }
        }
        if (k + 1 >= 3) {
            int S_ext[kFN][kFN];
            for (int i = 0; i < k; ++i) {
                for (int j = 0; j < k; ++j) S_ext[i][j] = ms.S_F[i][j];
                S_ext[i][k] = S_ext[k][i] = s_xf[i];
            }
            S_ext[k][k] = s_xx;
            if (rank_f7(S_ext, k + 1) > 2) return 1;  // Rank2_49
        }
        return 0;
    } else {
        // r == 12: Leg49 + Rank2_49 ONLY (Val7_Odd STRICTLY DISABLED at r == 12!).
        int64_t quad = 0;
        for (int a = 0; a < r; ++a) {
            int64_t row_s = 0;
            for (int b = 0; b < r; ++b) row_s += static_cast<int64_t>(ms.X1[a][b]) * cP[b];
            quad += static_cast<int64_t>(cP[a]) * (row_s % 49);
        }
        int d49 = mod49(diag - quad);
        if (d49 % 7 != 0) return 0;  // increases rank mod 7; skip mod-49 check
        int s_xf[kFN];
        for (int i = 0; i < k; ++i) {
            int64_t s = cF[i];
            for (int b = 0; b < r; ++b) s -= static_cast<int64_t>(ms.W49[i][b]) * cP[b];
            int r49 = mod49(s);
            if (r49 % 7 != 0) return 0;  // rank jump +2
            s_xf[i] = (r49 / 7) % 7;
        }
        int s_xx = (d49 / 7) % 7;
        for (int i = 0; i < k; ++i) {
            int d2 = mod7(ms.S_F[i][i] * s_xx - s_xf[i] * s_xf[i]);
            if (d2 == 3 || d2 == 5 || d2 == 6) return 1;
        }
        if (k + 1 >= 3) {
            int S_ext[kFN][kFN];
            for (int i = 0; i < k; ++i) {
                for (int j = 0; j < k; ++j) S_ext[i][j] = ms.S_F[i][j];
                S_ext[i][k] = S_ext[k][i] = s_xf[i];
            }
            S_ext[k][k] = s_xx;
            if (rank_f7(S_ext, k + 1) > 2) return 1;
        }
        return 0;
    }
}

static void mod49_343_self_test() {
    // Construct a rank-13 mod-7 symmetric matrix of size 15x15 and verify Hensel inverses mod 49 and mod 343.
    int B[15 * 15] = {};
    for (int i = 0; i < 13; ++i) B[i * 15 + i] = 10;
    B[0 * 15 + 1] = B[1 * 15 + 0] = 2;
    B[2 * 15 + 5] = B[5 * 15 + 2] = 1;
    B[13 * 15 + 13] = 49;  // v_7 = 2 -> must reject under Val7_Odd at r == 13!
    B[14 * 15 + 14] = 7;
    F7 f;
    for (int i = 0; i < 15; ++i) {
        int col[kCap];
        for (int j = 0; j < i; ++j) col[j] = mod7(B[i * 15 + j]);
        F7 nxt;
        if (!f7_extend(f, col, mod7(B[i * 15 + i]), 1000000000, false, nxt)) die("mod49 st f7");
        f = nxt;
    }
    if (f.rank != 13) die("mod49 st rank != 13");
    Mod49State ms;
    build_mod49_state(f, B, 15, 15, ms);
    for (int a = 0; a < 13; ++a)
        for (int b = 0; b < 13; ++b) {
            int64_t s1 = 0, s2 = 0;
            for (int c = 0; c < 13; ++c) {
                int bp = B[ms.P[a] * 15 + ms.P[c]];
                s1 += static_cast<int64_t>(bp) * ms.X1[c][b];
                s2 += static_cast<int64_t>(bp) * ms.X2[c][b];
            }
            if (mod49(s1) != (a == b ? 1 : 0)) die("Hensel X1 check failed");
            if (mod343(s2) != (a == b ? 1 : 0)) die("Hensel X2 check failed");
        }
    if (check_mod49_343_matrix(ms, true) != 2) die("Val7_Odd diagonal v7=2 did not reject at r=13");
    // Same v7=2 diagonal at r == 12 MUST PASS under Val7_Odd!
    B[12 * 15 + 12] = 0;
    if (!raw_mod49_343(B, 14, true)) die("Val7_Odd wrongly rejected at r=12");
}

// ================================================================ v3 exact integer path
// Everything in this section is integer-only (int64 / __int128 with overflow checks, GMP
// mpz fallback). No floating-point value is read or written here. It decides the v3 cuts:
//   * Corank0_Sq       (ConwayLattice.Corank0SqBridge.corank0_sq_M_{sQ,sS,rS,rQ})
//   * MsSExactSquare   (ConwayLattice.MsSExactSquare.msS_minor_isSquare)
//   * W15 Hasse corank 0 / 1 at every prime
//                      (ConwayLattice.HilbertReciprocityW15.pivot15_leadingMinors_hasse,
//                       pivot14_leadingMinors_hasse)
//   * Sylvester2_Mate  (ConwayLattice.Corank0SqBridge.sylvester_border2_det, PSD of the pair)
// The corank-2 (rank 13) W15 rule is deliberately NOT implemented.
// Exact-path functions are kept out of line so the FP audit can attribute instructions.
#define V3_EXACT __attribute__((noinline))
using u64 = uint64_t;
using u128 = unsigned __int128;

static std::string g_gate0_file;
static int g_msS_exact = 0;   // --msS-exact-sq
static int g_hasse = 0;       // 0 off, 1 = p in {2,7} only (--hasse-w15-p27), 2 = all primes
static int g_mate_sylv = 1;   // Sylvester2_Mate on by default (--mate-sylv-off)
static int g_corank0 = 1;     // Corank0_Sq on by default (--corank0-off)
static uint64_t g_k_w15_det = 0;
static uint64_t g_k_corank0 = 0, g_k_msS = 0, g_k_w15_p2 = 0, g_k_w15_p7 = 0, g_k_w15_odd = 0;
static uint64_t g_w15_checks = 0, g_k_sylv = 0, g_xpiv_builds = 0, g_xpiv_mpz = 0;
static uint64_t g_mpz_border = 0, g_factor_calls = 0, g_unfactored = 0, g_sylv_pairs = 0;

// ---- exact unsigned 64-bit number theory (all integer; deterministic)
static inline u64 mulmod64(u64 a, u64 b, u64 m) {
    return static_cast<u64>((static_cast<u128>(a) * b) % m);
}
static u64 powmod64(u64 a, u64 e, u64 m) {
    u64 r = 1 % m;
    a %= m;
    while (e) {
        if (e & 1) r = mulmod64(r, a, m);
        a = mulmod64(a, a, m);
        e >>= 1;
    }
    return r;
}
// Miller-Rabin with the first twelve primes as bases: deterministic for n < 3.3e24, so exact
// for every 64-bit n.
V3_EXACT static bool is_prime64(u64 n) {
    static const u64 bases[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    if (n < 2) return false;
    for (u64 p : bases) {
        if (n % p == 0) return n == p;
    }
    u64 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        ++s;
    }
    for (u64 a : bases) {
        u64 x = powmod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int i = 1; i < s; ++i) {
            x = mulmod64(x, x, n);
            if (x == n - 1) {
                comp = false;
                break;
            }
        }
        if (comp) return false;
    }
    return true;
}
static u64 gcd64(u64 a, u64 b) {
    while (b) {
        u64 t = a % b;
        a = b;
        b = t;
    }
    return a;
}
static u64 isqrt64(u64 n) {
    u64 lo = 0, hi = (n < 2) ? n : (static_cast<u64>(1) << 32);
    while (lo < hi) {
        u64 mid = lo + (hi - lo + 1) / 2;
        if (static_cast<u128>(mid) * mid <= n) lo = mid;
        else hi = mid - 1;
    }
    return lo;
}
// Pollard rho (Floyd cycle, polynomial x^2 + c, c = 1, 2, ... deterministic). n odd composite.
static u64 rho_split(u64 n) {
    for (u64 c = 1; c < 200; ++c) {
        u64 x = 2, y = 2, d = 1;
        auto f = [&](u64 v) { return (mulmod64(v, v, n) + c) % n; };
        while (d == 1) {
            x = f(x);
            y = f(f(y));
            d = gcd64(x > y ? x - y : y - x, n);
        }
        if (d != n) return d;
    }
    return 0;
}
static const int* small_primes(int& cnt) {
    static int ps[200];
    static int np = 0;
    if (!np) {
        for (int v = 2; v < 1000; ++v) {
            bool pr = true;
            for (int d = 2; d * d <= v; ++d)
                if (v % d == 0) {
                    pr = false;
                    break;
                }
            if (pr) ps[np++] = v;
        }
    }
    cnt = np;
    return ps;
}
// Full factorization of n >= 1: prime -> exponent. Returns false if a cofactor could not be
// split (never observed; the caller then refuses to reject on primes it does not know).
V3_EXACT static bool factor64(u64 n, std::vector<std::pair<u64, int>>& out) {
    ++g_factor_calls;
    out.clear();
    int np = 0;
    const int* ps = small_primes(np);
    for (int i = 0; i < np && n > 1; ++i) {
        u64 p = static_cast<u64>(ps[i]);
        if (n % p) continue;
        int e = 0;
        while (n % p == 0) {
            n /= p;
            ++e;
        }
        out.push_back({p, e});
    }
    std::vector<u64> stack;
    if (n > 1) stack.push_back(n);
    bool ok = true;
    std::vector<u64> primes;
    while (!stack.empty()) {
        u64 m = stack.back();
        stack.pop_back();
        if (m == 1) continue;
        if (is_prime64(m)) {
            primes.push_back(m);
            continue;
        }
        u64 s = isqrt64(m);
        if (s * s == m) {
            stack.push_back(s);
            stack.push_back(s);
            continue;
        }
        u64 d = rho_split(m);
        if (d == 0 || d == m) {
            ok = false;
            continue;
        }
        stack.push_back(d);
        stack.push_back(m / d);
    }
    std::sort(primes.begin(), primes.end());
    for (size_t i = 0; i < primes.size();) {
        size_t j = i;
        while (j < primes.size() && primes[j] == primes[i]) ++j;
        out.push_back({primes[i], static_cast<int>(j - i)});
        i = j;
    }
    return ok;
}
// Jacobi symbol (a / n), n odd positive.
static int jacobi64(u64 a, u64 n) {
    a %= n;
    int t = 1;
    while (a) {
        while ((a & 1) == 0) {
            a >>= 1;
            u64 r = n & 7;
            if (r == 3 || r == 5) t = -t;
        }
        std::swap(a, n);
        if ((a & 3) == 3 && (n & 3) == 3) t = -t;
        a %= n;
    }
    return n == 1 ? t : 0;
}
// Legendre symbol (u / p) for a signed integer u prime to the odd prime p.
static int legendre_s(int64_t u, u64 p) {
    u64 r;
    if (u >= 0) r = static_cast<u64>(u) % p;
    else r = (p - (static_cast<u64>(-u) % p)) % p;
    return jacobi64(r, p);
}
// Hilbert symbol (a, b)_p for nonzero integers a, b (|a|, |b| < 2^62) and a prime p
// (Serre, Cours d'arithmetique, ch. III Thm 1; the formula of BareissTelescoping.hilbertSym).
V3_EXACT static int hilb(int64_t a, int64_t b, u64 p) {
    int sa = a < 0 ? -1 : 1, sb = b < 0 ? -1 : 1;
    u64 ua = static_cast<u64>(a < 0 ? -a : a), ub = static_cast<u64>(b < 0 ? -b : b);
    int al = 0, be = 0;
    while (ua % p == 0) {
        ua /= p;
        ++al;
    }
    while (ub % p == 0) {
        ub /= p;
        ++be;
    }
    if (p == 2) {
        // units u = sa*ua, v = sb*ub (odd); residues mod 8.
        int u8 = static_cast<int>(ua & 7), v8 = static_cast<int>(ub & 7);
        if (sa < 0) u8 = (8 - u8) & 7;
        if (sb < 0) v8 = (8 - v8) & 7;
        int eu = (u8 & 3) == 3, ev = (v8 & 3) == 3;
        int wu = (u8 == 3 || u8 == 5), wv = (v8 == 3 || v8 == 5);
        int ex = (eu & ev) ^ ((al & 1) & wv) ^ ((be & 1) & wu);
        return ex ? -1 : 1;
    }
    int eps = static_cast<int>(((p - 1) / 2) & 1);
    int r = ((al & be & eps) & 1) ? -1 : 1;
    if (be & 1) r *= legendre_s(sa * static_cast<int64_t>(ua), p);
    if (al & 1) r *= legendre_s(sb * static_cast<int64_t>(ub), p);
    return r;
}
static inline int w15_target(u64 p) { return (p == 2 || p == 7) ? -1 : 1; }

static void number_theory_self_test() {
    // primality / factorization against trial division on a deterministic sample
    for (u64 n = 1; n < 20000; ++n) {
        bool pr = n >= 2;
        for (u64 d = 2; d * d <= n; ++d)
            if (n % d == 0) {
                pr = false;
                break;
            }
        if (pr != is_prime64(n)) die("is_prime64 small");
        std::vector<std::pair<u64, int>> f;
        if (!factor64(n, f)) die("factor64 small");
        u64 prod = 1;
        for (auto [p, e] : f)
            for (int i = 0; i < e; ++i) prod *= p;
        if (prod != n) die("factor64 product");
    }
    const u64 big[6] = {999999999989ULL, 1000000000039ULL * 1ULL, 1000003ULL * 999983ULL,
                        4294967291ULL * 4294967279ULL, 99999989ULL * 99999989ULL,
                        3ULL * 1000000007ULL * 998244353ULL};
    const bool isp[6] = {true, true, false, false, false, false};
    for (int i = 0; i < 6; ++i) {
        if (is_prime64(big[i]) != isp[i]) die("is_prime64 big");
        std::vector<std::pair<u64, int>> f;
        if (!factor64(big[i], f)) die("factor64 big");
        u128 prod = 1;
        for (auto [p, e] : f) {
            if (!is_prime64(p)) die("factor64 non-prime factor");
            for (int k = 0; k < e; ++k) prod *= p;
        }
        if (prod != big[i]) die("factor64 big product");
    }
    // Hilbert symbol: brute force (a,b)_p = 1 iff z^2 = a x^2 + b y^2 has a primitive solution
    // mod p^k (k = 3 for odd p, 5 for p = 2) for squarefree a, b in a small range.
    const int sq[] = {-15, -14, -13, -11, -10, -7, -6, -5, -3, -2, -1, 1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15};
    const u64 pl[4] = {2, 3, 5, 7};
    for (u64 p : pl) {
        int mod = (p == 2) ? 32 : static_cast<int>(p * p * p);
        for (int a : sq)
            for (int b : sq) {
                bool sol = false;
                for (int x = 0; x < mod && !sol; ++x)
                    for (int y = 0; y < mod && !sol; ++y)
                        for (int z = 0; z < mod && !sol; ++z) {
                            bool prim = (x % static_cast<int>(p)) || (y % static_cast<int>(p)) ||
                                        (z % static_cast<int>(p));
                            if (!prim) continue;
                            long long lhs = 1LL * z * z - 1LL * a * x * x - 1LL * b * y * y;
                            long long rr = lhs % mod;
                            if (rr < 0) rr += mod;
                            if (rr == 0) sol = true;
                        }
                int want = sol ? 1 : -1;
                if (hilb(a, b, p) != want) die("hilbert symbol brute-force mismatch");
                if (hilb(a, b, p) != hilb(b, a, p)) die("hilbert symbol symmetry");
            }
    }
}

// ---- exact symmetric Bareiss pivot data (integer only)
static void mpz_set_i128(mpz_t z, i128 v) {
    bool neg = v < 0;
    u128 a = neg ? static_cast<u128>(-(v + 1)) + 1 : static_cast<u128>(v);
    mpz_set_ui(z, static_cast<unsigned long>(static_cast<u64>(a >> 64)));
    mpz_mul_2exp(z, z, 64);
    mpz_add_ui(z, z, static_cast<unsigned long>(static_cast<u64>(a)));
    if (neg) mpz_neg(z, z);
}
static bool mpz_get_i128(const mpz_t z, i128& out) {
    if (mpz_sizeinbase(z, 2) > 126) return false;
    mpz_t a, hi;
    mpz_init(a);
    mpz_init(hi);
    mpz_abs(a, z);
    mpz_tdiv_q_2exp(hi, a, 64);
    u64 h = mpz_get_ui(hi);
    mpz_tdiv_r_2exp(a, a, 64);
    u64 l = mpz_get_ui(a);
    mpz_clear(a);
    mpz_clear(hi);
    i128 v = static_cast<i128>((static_cast<u128>(h) << 64) | l);
    out = mpz_sgn(z) < 0 ? -v : v;
    return true;
}

struct XPiv {
    bool psd = false;
    bool big = false;  // __int128 overflow: child minors are recomputed in GMP
    int n = 0, r = 0;
    int perm[kFN]{};   // perm[0..r-1] pivot rows (Bareiss order), rest free
    int A[kFN][kFN]{};  // original matrix (local indices)
    i128 U[kFN][kFN]{};  // U[k][j] (permuted indices j >= k) = row k after k steps
    i128 D[kFN + 1]{};   // D[0] = 1, D[k] = k-th leading minor in pivot order
};


// Symmetric fraction-free Bareiss with largest-diagonal pivoting on a PSD integer matrix.
V3_EXACT static void xpiv_build(const int* Ain, int stride, int n, XPiv& xp) {
    ++g_xpiv_builds;
    xp.n = n;
    xp.big = false;
    xp.psd = true;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) xp.A[i][j] = Ain[i * stride + j];
    i128 W[kFN][kFN];
    int orig[kFN];
    for (int i = 0; i < n; ++i) {
        orig[i] = i;
        for (int j = 0; j < n; ++j) W[i][j] = xp.A[i][j];
    }
    xp.D[0] = 1;
    i128 prev = 1;
    int rank = 0;
    bool overflow = false;
    for (int k = 0; k < n && !overflow; ++k) {
        int p = k;
        for (int i = k + 1; i < n; ++i)
            if (W[i][i] > W[p][p]) p = i;
        if (p != k) {
            for (int j = 0; j < n; ++j) std::swap(W[k][j], W[p][j]);
            for (int i = 0; i < n; ++i) std::swap(W[i][k], W[i][p]);
            for (int m = 0; m < k; ++m) std::swap(xp.U[m][k], xp.U[m][p]);
            std::swap(orig[k], orig[p]);
        }
        i128 piv = W[k][k];
        if (piv < 0) {
            xp.psd = false;
            break;
        }
        if (piv == 0) {
            for (int i = k; i < n; ++i)
                for (int j = k; j < n; ++j)
                    if (W[i][j] != 0) xp.psd = false;
            break;
        }
        for (int j = k; j < n; ++j) xp.U[k][j] = W[k][j];
        ++rank;
        xp.D[rank] = piv;
        for (int i = k + 1; i < n && !overflow; ++i)
            for (int j = k + 1; j <= i; ++j) {
                i128 upd;
                if (!elim_ff(piv, W[i][j], W[i][k], W[k][j], prev, upd)) {
                    overflow = true;
                    break;
                }
                W[i][j] = W[j][i] = upd;
            }
        prev = piv;
    }
    for (int t = 0; t < n; ++t) xp.perm[t] = orig[t];
    xp.r = rank;
    if (!overflow) return;
    // GMP redo of the whole factorization (pivot order recomputed identically).
    ++g_xpiv_mpz;
    xp.big = true;
    std::vector<__mpz_struct> Zs(static_cast<size_t>(n) * n);
    for (int i = 0; i < n; ++i) {
        orig[i] = i;
        for (int j = 0; j < n; ++j) mpz_init_set_si(&Zs[i * n + j], xp.A[i][j]);
    }
    mpz_t pv, num, tmp;
    mpz_init_set_si(pv, 1);
    mpz_init(num);
    mpz_init(tmp);
    rank = 0;
    xp.psd = true;
    for (int k = 0; k < n; ++k) {
        int p = k;
        for (int i = k + 1; i < n; ++i)
            if (mpz_cmp(&Zs[i * n + i], &Zs[p * n + p]) > 0) p = i;
        if (p != k) {
            for (int j = 0; j < n; ++j) mpz_swap(&Zs[k * n + j], &Zs[p * n + j]);
            for (int i = 0; i < n; ++i) mpz_swap(&Zs[i * n + k], &Zs[i * n + p]);
            std::swap(orig[k], orig[p]);
        }
        int sg = mpz_sgn(&Zs[k * n + k]);
        if (sg < 0) {
            xp.psd = false;
            break;
        }
        if (sg == 0) {
            for (int i = k; i < n; ++i)
                for (int j = k; j < n; ++j)
                    if (mpz_sgn(&Zs[i * n + j]) != 0) xp.psd = false;
            break;
        }
        ++rank;
        i128 dv = 0;
        xp.D[rank] = mpz_get_i128(&Zs[k * n + k], dv) ? dv : -1;  // -1: too large for i128
        for (int i = k + 1; i < n; ++i)
            for (int j = k + 1; j <= i; ++j) {
                mpz_mul(num, &Zs[k * n + k], &Zs[i * n + j]);
                mpz_mul(tmp, &Zs[i * n + k], &Zs[k * n + j]);
                mpz_sub(num, num, tmp);
                mpz_tdiv_qr(&Zs[i * n + j], tmp, num, pv);
                if (mpz_sgn(tmp) != 0) die("GMP Bareiss remainder != 0");
                mpz_set(&Zs[j * n + i], &Zs[i * n + j]);
            }
        mpz_set(pv, &Zs[k * n + k]);
    }
    for (int t = 0; t < n; ++t) xp.perm[t] = orig[t];
    xp.r = rank;
    for (auto& z : Zs) mpz_clear(&z);
    mpz_clear(pv);
    mpz_clear(num);
    mpz_clear(tmp);
}

// det of the (r+1)x(r+1) block on the pivot rows plus the bordering row (c, delta), in GMP.
V3_EXACT static void border_minor_mpz(const XPiv& xp, const int* c, int delta, mpz_t out) {
    ++g_mpz_border;
    int m = xp.r + 1;
    std::vector<__mpz_struct> Zs(static_cast<size_t>(m) * m);
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j) {
            int v;
            if (i < xp.r && j < xp.r) v = xp.A[xp.perm[i]][xp.perm[j]];
            else if (i < xp.r) v = c[xp.perm[i]];
            else if (j < xp.r) v = c[xp.perm[j]];
            else v = delta;
            mpz_init_set_si(&Zs[i * m + j], v);
        }
    mpz_t pv, num, tmp;
    mpz_init_set_si(pv, 1);
    mpz_init(num);
    mpz_init(tmp);
    // pivots 0..r-1 are nonzero (PD leading block), no row exchange needed
    for (int k = 0; k + 1 < m; ++k) {
        if (mpz_sgn(&Zs[k * m + k]) <= 0) die("border_minor_mpz: nonpositive pivot");
        for (int i = k + 1; i < m; ++i)
            for (int j = k + 1; j < m; ++j) {
                mpz_mul(num, &Zs[k * m + k], &Zs[i * m + j]);
                mpz_mul(tmp, &Zs[i * m + k], &Zs[k * m + j]);
                mpz_sub(num, num, tmp);
                mpz_tdiv_qr(&Zs[i * m + j], tmp, num, pv);
                if (mpz_sgn(tmp) != 0) die("GMP border remainder != 0");
            }
        mpz_set(pv, &Zs[k * m + k]);
    }
    mpz_set(out, &Zs[(m - 1) * m + (m - 1)]);
    for (auto& z : Zs) mpz_clear(&z);
    mpz_clear(pv);
    mpz_clear(num);
    mpz_clear(tmp);
}

// Exact D_{r+1} = det(M_{P+x}) by continuing the parent's Bareiss elimination on the new
// row (symmetric, so the new column equals the new row). Returns false on __int128 overflow.
V3_EXACT static bool border_minor_i128(const XPiv& xp, const int* c, int delta, i128& out) {
    int r = xp.r;
    i128 b[kFN + 1];
    for (int j = 0; j < r; ++j) b[j] = c[xp.perm[j]];
    b[r] = delta;
    i128 prev = 1;
    for (int k = 0; k < r; ++k) {
        i128 piv = xp.U[k][k];
        i128 t = b[k];
        for (int j = k + 1; j < r; ++j) {
            i128 u;
            if (!elim_ff(piv, b[j], t, xp.U[k][j], prev, u)) return false;
            b[j] = u;
        }
        i128 u;
        if (!elim_ff(piv, b[r], t, t, prev, u)) return false;
        b[r] = u;
        prev = piv;
    }
    out = b[r];
    return true;
}

// Exact bordered minor as mpz (always correct; int128 fast path when it fits).
V3_EXACT static void border_minor(const XPiv& xp, const int* c, int delta, mpz_t out) {
    i128 v;
    if (!xp.big && border_minor_i128(xp, c, delta, v)) {
        mpz_set_i128(out, v);
        return;
    }
    border_minor_mpz(xp, c, delta, out);
}

// Corank0_Sq: the part of the positive minor prime to lam is an exact square; with
// exact = true the whole minor must be a square (MsSExactSquare for M_sS).
V3_EXACT static bool corank0_sq_ok(const mpz_t det, int lam, bool exact) {
    if (mpz_sgn(det) <= 0) die("corank0_sq_ok: nonpositive minor");
    mpz_t v;
    mpz_init_set(v, det);
    if (!exact) {
        int l = lam;
        for (int p = 2; p <= l; ++p) {
            if (l % p) continue;
            while (l % p == 0) l /= p;
            while (mpz_divisible_ui_p(v, static_cast<unsigned long>(p)))
                mpz_divexact_ui(v, v, static_cast<unsigned long>(p));
        }
    }
    bool sq = mpz_perfect_square_p(v) != 0;
    mpz_clear(v);
    return sq;
}

// W15 parent data for an M_sS block of rank r in {13, 14} with leading minors D_1..D_r.
struct W15Par {
    int r = 0;
    int64_t Dr = 0;
    bool unfactored = false;
    std::vector<u64> primes;    // {2, 7} and every odd prime of odd valuation in some D_k
    std::vector<int8_t> pi;     // prod_{k=1}^{r-1} (D_k, -D_{k+1})_p
};

static int64_t d_as_i64(i128 v) {
    if (v <= 0 || v > (static_cast<i128>(1) << 62)) die("W15: leading minor outside (0, 2^62]");
    return static_cast<int64_t>(v);
}

V3_EXACT static void w15_parent(const XPiv& xp, W15Par& wp) {
    wp = W15Par{};
    wp.r = xp.r;
    std::vector<int64_t> D(xp.r + 1);
    for (int k = 1; k <= xp.r; ++k) D[k] = d_as_i64(xp.D[k]);
    wp.Dr = D[xp.r];
    wp.primes.push_back(2);
    wp.primes.push_back(7);
    if (g_hasse >= 2) {
        std::vector<std::pair<u64, int>> f;
        for (int k = 1; k <= xp.r; ++k) {
            if (!factor64(static_cast<u64>(D[k]), f)) wp.unfactored = true;
            for (auto [p, e] : f)
                if (p != 2 && (e & 1) &&
                    std::find(wp.primes.begin(), wp.primes.end(), p) == wp.primes.end())
                    wp.primes.push_back(p);
        }
    }
    for (u64 p : wp.primes) {
        int v = 1;
        for (int k = 1; k < xp.r; ++k) v *= hilb(D[k], -D[k + 1], p);
        wp.pi.push_back(static_cast<int8_t>(v));
    }
}

// W15 verdict for the child block with new leading minor Dn = D_{r+1} > 0, R = r + 1.
// Returns 0 accept, 1 = det not a square (corank 0), 2 / 7 / 3 = rejected at p = 2 / p = 7 /
// an odd prime p != 7.
V3_EXACT static int w15_child(const W15Par& wp, int64_t Dn) {
    ++g_w15_checks;
    int R = wp.r + 1;
    bool cor1 = (R == 14);
    // corank 0: the classes must be equal, so det must be 1 mod squares (an integer square)
    if (R == 15) {
        u64 sq = isqrt64(static_cast<u64>(Dn));
        if (sq * sq != static_cast<u64>(Dn)) return 1;
    }
    for (size_t i = 0; i < wp.primes.size(); ++i) {
        u64 p = wp.primes[i];
        int v = wp.pi[i] * hilb(wp.Dr, -Dn, p);
        if (cor1) v *= hilb(Dn, -1, p);
        if (v != w15_target(p)) return p == 2 ? 2 : (p == 7 ? 7 : 3);
    }
    if (g_hasse >= 2) {
        std::vector<std::pair<u64, int>> f;
        if (!factor64(static_cast<u64>(Dn), f)) ++g_unfactored;
        for (auto [p, e] : f) {
            if (p == 2 || !(e & 1)) continue;
            if (std::find(wp.primes.begin(), wp.primes.end(), p) != wp.primes.end()) continue;
            int v = hilb(wp.Dr, -Dn, p);
            if (cor1) v *= hilb(Dn, -1, p);
            if (v != w15_target(p)) return 3;
        }
    }
    return 0;
}

// Stand-alone W15 verdict on a PSD integer matrix (Gate 0 harness, frame controls).
// Returns rank in *rank_out; verdict 1 accept, 0 reject. Rank != 14, 15: accept (no rule).
V3_EXACT static int w15_matrix_verdict(const int* A, int n, int* rank_out, bool* unf) {
    XPiv xp;
    xpiv_build(A, n, n, xp);
    *rank_out = xp.r;
    *unf = false;
    if (!xp.psd) return 0;
    if (xp.r != 14 && xp.r != 15) return 1;
    if (xp.big) die("w15_matrix_verdict: overflow");
    if (xp.r == 15) {
        mpz_t d;
        mpz_init(d);
        mpz_set_i128(d, xp.D[15]);
        bool sq = corank0_sq_ok(d, 28, true);
        mpz_clear(d);
        if (!sq) return 0;  // det must be a square (MsSExactSquare)
    }
    // treat the block as parent of rank r-1 plus one child minor
    XPiv par = xp;
    par.r = xp.r - 1;
    W15Par wp;
    w15_parent(par, wp);
    *unf = wp.unfactored;
    uint64_t before = g_unfactored;
    int rc = w15_child(wp, d_as_i64(xp.D[xp.r]));
    if (g_unfactored != before) *unf = true;
    return rc == 0 ? 1 : 0;
}

// ---------------------------------------------------------------- hash & state
static uint64_t mix64(uint64_t h) {
    h += 0x9E3779B97F4A7C15ULL;
    h = (h ^ (h >> 30)) * 0xBF58476D1CE4E5B9ULL;
    h = (h ^ (h >> 27)) * 0x94D049BB133111EBULL;
    return h ^ (h >> 31);
}

template <int M>
struct St {
    using G = Geo<M>;
    static constexpr int ORB = G::ORB;
    int n = 0;
    int placed[ORB];
    uint8_t inI[ORB];
    int8_t Q[ORB][ORB];
    int8_t S[ORB][ORB];
    int16_t esum[ORB][M];
    int16_t ssum[ORB][M];
    int16_t rows[ORB];
    uint8_t has2[ORB];
    int16_t dQ[ORB][ORB];
    int16_t rS[ORB][ORB];
    int16_t ecount[M];
    F7 f7;
    void reset() {
        std::memset(this, 0, sizeof(*this));
        f7.det = 1;
    }
    void apply(int x, const int* q, const int* s) {
        for (int i = 0; i < n; ++i) {
            int w = placed[i];
            Q[x][w] = Q[w][x] = static_cast<int8_t>(q[w]);
            S[x][w] = S[w][x] = static_cast<int8_t>(s[w]);
        }
        for (int i = 0; i < n; ++i) {
            int w = placed[i];
            int dq = 4 - G::MQ[x][w] - q[w];
            int rs = -(G::GM[x][w] + s[w]);
            for (int j = 0; j < n; ++j) {
                int v = placed[j];
                int qv = q[v];
                if (qv && Q[w][v]) {
                    dq -= qv * Q[w][v];
                    rs -= s[v] * S[w][v];
                }
            }
            dQ[x][w] = dQ[w][x] = static_cast<int16_t>(dq);
            rS[x][w] = rS[w][x] = static_cast<int16_t>(rs);
        }
        int pos[ORB], np = 0;
        for (int i = 0; i < n; ++i)
            if (q[placed[i]]) pos[np++] = placed[i];
        for (int i = 0; i < np; ++i)
            for (int j = i + 1; j < np; ++j) {
                int w = pos[i], w2 = pos[j];
                dQ[w][w2] = static_cast<int16_t>(dQ[w][w2] - q[w] * q[w2]);
                dQ[w2][w] = dQ[w][w2];
                rS[w][w2] = static_cast<int16_t>(rS[w][w2] - s[w] * s[w2]);
                rS[w2][w] = rS[w][w2];
            }
        for (int i = 0; i < n; ++i) {
            int w = placed[i];
            int qq = q[w], ss = s[w];
            for (int t = 0; t < 2; ++t) {
                int e = G::EDGE[w][t];
                esum[x][e] = static_cast<int16_t>(esum[x][e] + qq);
                ssum[x][e] = static_cast<int16_t>(ssum[x][e] + G::GV[e][w] * ss);
            }
            for (int t = 0; t < 2; ++t) {
                int e = G::EDGE[x][t];
                esum[w][e] = static_cast<int16_t>(esum[w][e] + qq);
                ssum[w][e] = static_cast<int16_t>(ssum[w][e] + G::GV[e][x] * ss);
            }
            rows[w] = static_cast<int16_t>(rows[w] + qq);
            if (qq == 2) has2[w] = 1;
        }
        int sumq = 0, h2 = 0;
        for (int i = 0; i < n; ++i) {
            sumq += q[placed[i]];
            if (q[placed[i]] == 2) h2 = 1;
        }
        rows[x] = static_cast<int16_t>(sumq);
        has2[x] = static_cast<uint8_t>(h2);
        for (int t = 0; t < 2; ++t) ++ecount[G::EDGE[x][t]];
        placed[n++] = x;
        inI[x] = 1;
    }
    void load_dense(const int* orbits, int nn, const int* Qd, const int* Sd) {
        reset();
        for (int i = 0; i < nn; ++i) {
            int q[ORB], s[ORB];
            std::memset(q, 0, sizeof q);
            std::memset(s, 0, sizeof s);
            for (int j = 0; j < i; ++j) {
                q[orbits[j]] = Qd[i * nn + j];
                s[orbits[j]] = Sd[i * nn + j];
            }
            apply(orbits[i], q, s);
        }
    }
    bool attach_f7(bool leg) {
        F7 f;
        f.det = 1;
        int coeff = G::COEFF[0];
        for (int i = 0; i < n; ++i) {
            int o = placed[i];
            int col[kCap];
            for (int j = 0; j < i; ++j) {
                int w = placed[j];
                col[j] = mod7(G::C[0][o][w] + coeff * S[o][w]);
            }
            F7 nxt;
            if (!f7_extend(f, col, mod7(G::C[0][o][o]), 1000000000, false, nxt)) return false;
            f = nxt;
        }
        if (leg && f.rank == kR13 && !is_qr(f.det)) return false;
        if (leg && f.rank > kR13) return false;
        f7 = f;
        return true;
    }
    bool extend_f7(int x, const int* s) {
        int col[kCap];
        int coeff = G::COEFF[0];
        for (int j = 0; j < n; ++j) {
            int w = placed[j];
            col[j] = mod7(G::C[0][x][w] + coeff * s[w]);
        }
        F7 nxt;
        if (!f7_extend(f7, col, mod7(G::C[0][x][x]), kR13, true, nxt)) return false;
        f7 = nxt;
        return true;
    }
    bool extend_f7_copy_ok(int x, const int* s) const {
        int col[kCap];
        int coeff = G::COEFF[0];
        for (int j = 0; j < n; ++j) {
            int w = placed[j];
            col[j] = mod7(G::C[0][x][w] + coeff * s[w]);
        }
        F7 nxt;
        return f7_extend(f7, col, mod7(G::C[0][x][x]), kR13, true, nxt);
    }
};

// ---------------------------------------------------------------- Laws & Hierarchy
template <int M>
static int q_at(const St<M>& st, int x, const int* q, int a, int b) {
    if (a == x) return q[b];
    if (b == x) return q[a];
    return st.Q[a][b];
}

struct HierCfg {
    int tier = 0;      // 0=star, 1=single_arc, 2=kneser0
    bool no_c4 = false;
};

static HierCfg compute_hier(const St<7>& root) {
    HierCfg h;
    if (root.n < 12) return h;
    for (int i = 0; i < 12; ++i)
        if (root.placed[i] != i) return h;
    bool has_star = false, has_k1 = false, has_c4 = false;
    for (int i = 0; i < 12; ++i)
        for (int j = 0; j < 12; ++j)
            if ((i / 2) != (j / 2) && root.Q[i][j] == 2) has_star = true;
    for (int c = 0; c < 6; ++c)
        if (root.Q[2 * c][2 * c + 1] == 1) has_k1 = true;
    for (int a = 0; a < 12 && !has_c4; ++a)
        for (int b = a + 1; b < 12 && !has_c4; ++b) {
            int common = 0;
            for (int c = 0; c < 12; ++c)
                if (c != a && c != b && root.Q[a][c] == 1 && root.Q[b][c] == 1) ++common;
            if (common >= 2) has_c4 = true;
        }
    if (has_star) {
        h.tier = 0;
        h.no_c4 = false;
    } else if (has_k1) {
        h.tier = 1;
        h.no_c4 = false;  // NEVER set no_c4 on single_arc!
    } else {
        h.tier = 2;
        h.no_c4 = !has_c4;
    }
    return h;
}

template <int M>
static bool laws_extend(const St<M>& st, int x, const int* q, int mode_id, const HierCfg& hier) {
    using G = Geo<M>;
    constexpr int ORB = G::ORB;
    int partner[ORB];
    for (int i = 0; i < ORB; ++i) partner[i] = -1;
    for (int i = 0; i < st.n; ++i) {
        int o = st.placed[i];
        int p = -1;
        for (int j = 0; j < st.n; ++j)
            if (st.Q[o][st.placed[j]] == 2) {
                p = st.placed[j];
                break;
            }
        if (q[o] == 2) p = x;
        partner[o] = p;
    }
    int px = -1;
    for (int i = 0; i < st.n; ++i)
        if (q[st.placed[i]] == 2) {
            px = st.placed[i];
            break;
        }
    partner[x] = px;

    // Mode D1 canonical line hierarchy for x >= 12.
    if (mode_id == MODE_D1 && M == 7 && x >= 12) {
        if (hier.tier >= 1 && px >= 0 && G::MQ[x][px] == 1) return false;
        if (hier.tier >= 2) {
            int mx = x ^ 1;
            if (st.inI[mx] && q[mx] == 1) return false;
        }
        if (hier.no_c4) {
            for (int t = 0; t < 2; ++t) {
                int v = G::EDGE[x][t];
                if (v == 0) continue;
                int q1[16], nq1 = 0;
                for (int k = 0; k < G::NONL[v]; ++k) {
                    int u = G::ONL[v][k];
                    if (st.inI[u] && q[u] == 1) q1[nq1++] = u;
                }
                if (nq1 >= 2) {
                    for (int k = 0; k < G::NONL[v]; ++k) {
                        int z = G::ONL[v][k];
                        if (!st.inI[z]) continue;
                        for (int a = 0; a < nq1; ++a) {
                            int u1 = q1[a];
                            if (u1 == z || st.Q[u1][z] != 1) continue;
                            for (int b = a + 1; b < nq1; ++b) {
                                int u2 = q1[b];
                                if (u2 != z && st.Q[u2][z] == 1) return false;
                            }
                        }
                    }
                }
            }
        }
    }

    int nodes[kCap];
    int nn = st.n;
    for (int i = 0; i < st.n; ++i) nodes[i] = st.placed[i];
    nodes[nn++] = x;

    // Mode III / D1 pre-CD08 Lean laws: Z2SingleArc.arc_partner & Z2BaseAB.a1_star_cross.
    if (mode_id >= MODE_III && M == 7) {
        for (int i = 0; i < nn; ++i) {
            int o = nodes[i], p = partner[o];
            if (p < 0 || G::MQ[o][p] != 1) continue;
            int mo = o ^ 1;
            if (mo != x && !st.inI[mo]) continue;
            // arc_partner: Q[o][o^1] == 1 && Q[o][p] == 2 => Mq[o][p] == 0.
            if (q_at(st, x, q, o, mo) == 1) return false;
            // a1_star_cross: Q[o][p] == 2 && Mq[o][p] == 1 => Q[p][o^1] == 0.
            if (q_at(st, x, q, p, mo) != 0) return false;
        }
    }

    // Track I law: a3.
    for (int i = 0; i < nn; ++i) {
        int o = nodes[i], p = partner[o];
        if (p < 0) continue;
        for (int j = 0; j < nn; ++j) {
            int w = nodes[j];
            if (q_at(st, x, q, w, o) == 1 && q_at(st, x, q, w, p) == 1) {
                int wp = partner[w];
                if (wp < 0) continue;
                if (q_at(st, x, q, wp, o) || q_at(st, x, q, wp, p)) return false;
            }
        }
    }

    // Track I law: arc.
    for (int i = 0; i < nn; ++i) {
        int o = nodes[i], mo = o ^ 1;
        if (mo != x && !st.inI[mo]) continue;
        if (q_at(st, x, q, o, mo) != 1) continue;
        for (int j = 0; j < nn; ++j) {
            int w = nodes[j];
            if (G::MQ[o][w] == 1 && q_at(st, x, q, o, w) * q_at(st, x, q, mo, w) != 0)
                return false;
        }
    }

    int done[2], ndone = 0;
    for (int t = 0; t < 2; ++t) {
        int e = G::EDGE[x][t];
        if (st.ecount[e] + 1 == G::PER) done[ndone++] = e;
    }
    if (!ndone) return true;

    for (int di = 0; di < ndone; ++di) {
        int e = done[di];
        int line[32], nl = 0;
        for (int k = 0; k < G::NONL[e]; ++k) {
            int o = G::ONL[e][k];
            if (st.inI[o] || o == x) line[nl++] = o;
        }
        if (nl != G::PER) return false;
        int off = 0;
        for (int i = 0; i < nl; ++i) {
            int p = partner[line[i]];
            bool in_line = false;
            if (p >= 0)
                for (int k = 0; k < nl; ++k)
                    if (line[k] == p) in_line = true;
            if (p < 0 || !in_line) ++off;
        }
        if (off == 2) return false;
        int nbrs[32][32], nnbr[32] = {};
        for (int i = 0; i < nl; ++i)
            for (int j = 0; j < nl; ++j)
                if (i != j && q_at(st, x, q, line[i], line[j]) == 1) nbrs[i][nnbr[i]++] = j;
        bool seen[32] = {};
        for (int i = 0; i < nl; ++i) {
            if (seen[i] || nnbr[i] != 2) continue;
            seen[i] = true;
            int cyc = 1, prev = i, cur = nbrs[i][0], guard = 0;
            bool good = true;
            while (cur != i) {
                if (seen[cur] || nnbr[cur] != 2) {
                    good = false;
                    break;
                }
                seen[cur] = true;
                ++cyc;
                int a = nbrs[cur][0], b = nbrs[cur][1];
                int nxt = a != prev ? a : b;
                prev = cur;
                cur = nxt;
                if (++guard > G::PER) {
                    good = false;
                    break;
                }
            }
            if (good && (cyc % 2 == 1)) return false;
        }
    }

    auto base_index = [](int a, int b) {
        int idx = 0;
        for (int i = 0; i < a; ++i) idx += (M - 1 - i);
        return idx + (b - a - 1);
    };
    int xb = x / 2;
    uint8_t in_set[ORB];
    for (int o = 0; o < ORB; ++o) in_set[o] = st.inI[o];
    in_set[x] = 1;
    for (int di = 0; di < ndone; ++di) {
        int e = done[di];
        int bases[8], nb = 0;
        for (int j = 0; j < M; ++j) {
            if (j == e) continue;
            int a = e < j ? e : j, b = e < j ? j : e;
            bases[nb++] = base_index(a, b);
        }
        for (int i = 0; i < nb; ++i)
            for (int j = i + 1; j < nb; ++j)
                for (int k = j + 1; k < nb; ++k) {
                    int tri[3] = {bases[i], bases[j], bases[k]};
                    if (tri[0] != xb && tri[1] != xb && tri[2] != xb) continue;
                    int orbs[6];
                    bool all = true;
                    for (int t = 0; t < 3; ++t) {
                        orbs[2 * t] = 2 * tri[t];
                        orbs[2 * t + 1] = orbs[2 * t] + 1;
                        if (!in_set[orbs[2 * t]] || !in_set[orbs[2 * t + 1]]) all = false;
                    }
                    if (!all) continue;
                    uint8_t inside[ORB] = {};
                    for (int t = 0; t < 6; ++t) inside[orbs[t]] = 1;
                    bool closed = true;
                    for (int t = 0; t < 6 && closed; ++t)
                        for (int w = 0; w < ORB; ++w) {
                            if (!in_set[w] || inside[w]) continue;
                            if (q_at(st, x, q, orbs[t], w) > 0) {
                                closed = false;
                                break;
                            }
                        }
                    if (closed) return false;
                }
    }
    return true;
}

// ---------------------------------------------------------------- Candidate Generator with Inline Right-to-Left F7 RREF
template <int M>
struct Gen {
    using G = Geo<M>;
    static constexpr int ORB = G::ORB;
    const St<M>* st;
    int x, n;
    int order[kCap];
    int domq[ORB][8], doms[ORB][8], nd[ORB];
    int capx[8];
    uint8_t complete_x[8];
    int closes[kCap][8], ncloses[kCap];
    int nbr_u[ORB][ORB], nbr_q[ORB][ORB], nbr_s[ORB][ORB], nbr_n[ORB];
    int qv[ORB], sv[ORB];
    int Bx[ORB], Ax[ORB], esx[8], ssx[8];
    int tot = 0, two = 0;
    int asg[kCap], asg_n = 0;
    // Inline right-to-left F7 RREF equations (at most one equation per last_pos).
    int use_l3 = 0;
    int eq_at_pos[kCap];
    int eq_rhs[kCap];
    int eq_nterms[kCap];
    int eq_tpos[kCap][kCap];
    int eq_tcoef[kCap][kCap];
    std::vector<std::vector<int>>* out_q;
    std::vector<std::vector<int>>* out_s;
    void push_out() {
        out_q->emplace_back(ORB, 0);
        out_s->emplace_back(ORB, 0);
        for (int i = 0; i < n; ++i) {
            int w = st->placed[i];
            out_q->back()[w] = qv[w];
            out_s->back()[w] = sv[w];
        }
    }
    void rec(int pos);
};

static int g_gen_skip = 0;  // experiment: 1 F7 eqs, 2 Bx/Ax, 4 pairwise, 8 L3, 16 closes, 32 caps
template <int M>
void Gen<M>::rec(int pos) {
    using G = Geo<M>;
    ++g_rec_calls;
    if (pos == n) {
        push_out();
        return;
    }
    auto iabs = [](int v) { return v < 0 ? -v : v; };
    int w = order[pos];

    // Check inline right-to-left F7 RREF linear equation ending at `pos` BEFORE pairwise bounds.
    int req_s_flag = 0;
    int req_s = 0;
    int erow = (g_gen_skip & 1) ? -1 : eq_at_pos[pos];
    if (erow >= 0) {
        int rsum = 0;
        int nt = eq_nterms[erow];
        for (int k = 0; k < nt; ++k) {
            int p_prev = eq_tpos[erow][k];
            rsum += eq_tcoef[erow][k] * sv[order[p_prev]];
        }
        int need_mod = mod7(eq_rhs[erow] - rsum);
        if (need_mod != 0 && need_mod != 1 && need_mod != 6) return;
        req_s_flag = 1;
        req_s = (need_mod == 6) ? -1 : need_mod;
    }

    int no = nd[w];
    for (int oi = 0; oi < no; ++oi) {
        int q = domq[w][oi], s = doms[w][oi];
        if (req_s_flag && s != req_s) continue;
        if (q == 2 && two) continue;
        if (tot + q > G::PER) continue;
        bool bad = false;
        for (int t = 0; t < 2; ++t) {
            int e = G::EDGE[w][t];
            if (esx[e] + q > capx[e]) bad = true;
        }
        if (g_gen_skip & 32) bad = false;
        if (bad) continue;
        Bx[w] -= q;
        Ax[w] -= s;
        int touched_u[kCap], touched_q[kCap], touched_s[kCap], nt = 0;
        touched_u[nt] = w;
        touched_q[nt] = 1;
        touched_s[nt] = 1;
        ++nt;
        int aw = iabs(Ax[w]);
        if (!(g_gen_skip & 2) && (Bx[w] < aw || ((Bx[w] - aw) & 1))) bad = true;
        if (!bad && q) {
            for (int k = 0; k < nbr_n[w]; ++k) {
                int u = nbr_u[w][k];
                Bx[u] -= q * nbr_q[w][k];
                Ax[u] -= s * nbr_s[w][k];
                touched_u[nt] = u;
                touched_q[nt] = nbr_q[w][k];
                touched_s[nt] = nbr_s[w][k];
                ++nt;
                int au = iabs(Ax[u]);
                if (!(g_gen_skip & 2) && (Bx[u] < au || ((Bx[u] - au) & 1))) {
                    bad = true;
                    break;
                }
            }
        }
        if (!bad && q && !(g_gen_skip & 4)) {
            for (int i = 0; i < asg_n; ++i) {
                int w2 = asg[i];
                int dq = st->dQ[w][w2] - q * qv[w2];
                int rs = st->rS[w][w2] - s * sv[w2];
                int ar = iabs(rs);
                if (dq < ar || ((dq - ar) & 1)) {
                    bad = true;
                    break;
                }
            }
        }
        int added = 0;
        if (!bad) {
            for (int t = 0; t < 2; ++t) {
                int e = G::EDGE[w][t];
                esx[e] += q;
                ssx[e] += G::GV[e][w] * s;
                if (use_l3 && !(g_gen_skip & 8) && iabs(ssx[e]) > capx[e] - esx[e]) bad = true;
            }
            added = 1;
            for (int ci = 0; ci < ncloses[pos]; ++ci) {
                int e = closes[pos][ci];
                if (!(g_gen_skip & 16) && (esx[e] != capx[e] || ssx[e] != 0)) bad = true;
            }
            if (!bad) {
                qv[w] = q;
                sv[w] = s;
                tot += q;
                int old2 = two;
                if (q == 2) two = 1;
                int pushed = 0;
                if (q) {
                    asg[asg_n++] = w;
                    pushed = 1;
                }
                rec(pos + 1);
                if (pushed) --asg_n;
                two = old2;
                tot -= q;
                qv[w] = 0;
                sv[w] = 0;
            }
        }
        if (added) {
            for (int t = 0; t < 2; ++t) {
                int e = G::EDGE[w][t];
                esx[e] -= q;
                ssx[e] -= G::GV[e][w] * s;
            }
        }
        for (int i = nt - 1; i >= 0; --i) {
            int u = touched_u[i];
            Bx[u] += q * touched_q[i];
            Ax[u] += s * touched_s[i];
        }
    }
}

template <int M>
static void enumerate_rows(const St<M>& st, int x, int mode_id, const HierCfg& hier,
                           std::vector<std::vector<int>>& oq, std::vector<std::vector<int>>& os) {
    using G = Geo<M>;
    oq.clear();
    os.clear();
    if (st.n == 0) return;
    Gen<M> g;
    g.st = &st;
    g.x = x;
    g.n = st.n;
    g.use_l3 = (mode_id >= MODE_III) ? 1 : 0;
    std::memset(g.nd, 0, sizeof g.nd);
    std::memset(g.qv, 0, sizeof g.qv);
    std::memset(g.sv, 0, sizeof g.sv);
    for (int i = 0; i < st.n; ++i) g.eq_at_pos[i] = -1;

    for (int i = 0; i < st.n; ++i) {
        int w = st.placed[i];
        int ub = 2;
        if ((x / 2) == (w / 2)) ub = 1;
        else if (st.has2[w]) ub = 1;
        // Sound D1 canonical hierarchy domain tightenings for x >= 12.
        if (mode_id == MODE_D1 && M == 7 && x >= 12) {
            if (hier.tier >= 1 && G::MQ[x][w] == 1 && ub > 1) ub = 1;
            if (hier.tier >= 2 && (x ^ 1) == w) ub = 0;
        }
        ub = std::min(ub, G::PER - st.rows[w]);
        int forced = -999;
        bool badf = false;
        for (int t = 0; t < 2; ++t) {
            int e = G::EDGE[x][t];
            int capw = 4 - 2 * G::E[e][w];
            int rem = capw - st.esum[w][e];
            if (rem < ub) ub = rem;
            if (st.ecount[e] + 1 == G::PER) {
                if (forced == -999) forced = rem;
                else if (forced != rem) badf = true;
            }
        }
        if (ub < 0 || badf) {
            g.nd[w] = 0;
            continue;
        }
        int qs[4], nq = 0;
        if (forced != -999) qs[nq++] = forced;
        else
            for (int v = 0; v <= ub; ++v) qs[nq++] = v;
        uint8_t seen[4] = {};
        for (int qi = 0; qi < nq; ++qi) {
            int qv = qs[qi];
            if (qv < 0 || qv > ub || seen[qv]) continue;
            seen[qv] = 1;
            if (qv == 2 && (st.has2[w] || (x / 2) == (w / 2))) continue;
            if (4 - G::MQ[x][w] - qv < 0) continue;
            int svals[2], ns = 0;
            if (qv != 1) {
                svals[ns++] = 0;
            } else {
                svals[ns++] = 1;
                svals[ns++] = -1;
            }
            for (int si = 0; si < ns; ++si) {
                int s = svals[si];
                bool ok = true;
                for (int t = 0; t < 2 && ok; ++t) {
                    int e = G::EDGE[x][t];
                    int nss = st.ssum[w][e] + G::GV[e][x] * s;
                    if (st.ecount[e] + 1 == G::PER) {
                        if (nss != 0) ok = false;
                    } else if (mode_id >= MODE_III) {
                        int need = (4 - 2 * G::E[e][w]) - st.esum[w][e] - qv;
                        if (std::abs(nss) > need) ok = false;
                    }
                }
                if (ok && g.nd[w] < 8) {
                    g.domq[w][g.nd[w]] = qv;
                    g.doms[w][g.nd[w]] = s;
                    ++g.nd[w];
                }
            }
        }
    }
    for (int i = 0; i < st.n; ++i)
        if (g.nd[st.placed[i]] == 0) return;

    int idx[kCap];
    for (int i = 0; i < st.n; ++i) idx[i] = i;
    std::sort(idx, idx + st.n, [&](int a, int b) {
        int da = g.nd[st.placed[a]], db = g.nd[st.placed[b]];
        if (da != db) return da < db;
        return a < b;
    });
    for (int i = 0; i < st.n; ++i) g.order[i] = st.placed[idx[i]];

    // Inline right-to-left F7 RREF linear equations (active in modes II, III, D1 when m=7, rank>=12, |F|>=1).
    if (mode_id >= MODE_II && M == 7 && st.f7.rank >= kR13 - 1) {
        int r = st.f7.rank;
        int nf = st.n - r;
        if (nf >= 1) {
            uint8_t is_p[kCap] = {};
            for (int a = 0; a < r; ++a) is_p[st.f7.piv[a]] = 1;
            int free_idx[kCap], nfi = 0;
            for (int i = 0; i < st.n; ++i)
                if (!is_p[i]) free_idx[nfi++] = i;

            int eq[kCap][kCap]{};
            int rhs[kCap]{};
            for (int fi = 0; fi < nfi; ++fi) {
                int f = free_idx[fi];
                int v_orig[kCap]{};
                v_orig[f] = 1;
                for (int a = 0; a < r; ++a) {
                    int s = 0;
                    for (int b = 0; b < r; ++b) s += st.f7.Mm[f][st.f7.piv[b]] * st.f7.inv[b][a];
                    v_orig[st.f7.piv[a]] = mod7(-s);
                }
                // Equation: v . s === 2 * (v . (-G[x, .])) (mod 7), and C[0][x][w] == -GM[x][w].
                int dot_c = 0;
                for (int i = 0; i < st.n; ++i) {
                    if (v_orig[i]) dot_c += v_orig[i] * mod7(G::C[0][x][st.placed[i]]);
                }
                rhs[fi] = mod7(2 * dot_c);
                for (int pos = 0; pos < st.n; ++pos) eq[fi][pos] = v_orig[idx[pos]];
            }

            // Right-to-left Gauss-Jordan RREF over F_7.
            int cur = 0;
            int lp_of[kCap];
            for (int col = st.n - 1; col >= 0 && cur < nfi; --col) {
                int piv = -1;
                for (int row = cur; row < nfi; ++row) {
                    if (eq[row][col] != 0) {
                        piv = row;
                        break;
                    }
                }
                if (piv < 0) continue;
                if (piv != cur) {
                    for (int j = 0; j < st.n; ++j) std::swap(eq[cur][j], eq[piv][j]);
                    std::swap(rhs[cur], rhs[piv]);
                }
                int inv_c = kInv7[eq[cur][col]];
                for (int j = 0; j <= col; ++j) eq[cur][j] = mod7(eq[cur][j] * inv_c);
                rhs[cur] = mod7(rhs[cur] * inv_c);
                for (int row = 0; row < nfi; ++row) {
                    if (row == cur || eq[row][col] == 0) continue;
                    int fac = eq[row][col];
                    for (int j = 0; j <= col; ++j) eq[row][j] = mod7(eq[row][j] - fac * eq[cur][j]);
                    rhs[row] = mod7(rhs[row] - fac * rhs[cur]);
                }
                lp_of[cur] = col;
                ++cur;
            }
            // Inconsistent zero row => immediate 0 candidates!
            for (int row = cur; row < nfi; ++row) {
                if (rhs[row] != 0) return;
            }
            for (int row = 0; row < cur; ++row) {
                int lp = lp_of[row];
                g.eq_at_pos[lp] = row;
                g.eq_rhs[row] = rhs[row];
                int nt = 0;
                for (int j = 0; j < lp; ++j) {
                    if (eq[row][j] != 0) {
                        g.eq_tpos[row][nt] = j;
                        g.eq_tcoef[row][nt] = eq[row][j];
                        ++nt;
                    }
                }
                g.eq_nterms[row] = nt;
            }
        }
    }

    for (int e = 0; e < M; ++e) {
        g.capx[e] = 4 - 2 * G::E[e][x];
        g.complete_x[e] = st.ecount[e] == G::PER - G::E[e][x];
    }
    int last_on[8];
    for (int e = 0; e < M; ++e) last_on[e] = -1;
    for (int pos = 0; pos < st.n; ++pos) {
        int w = g.order[pos];
        last_on[G::EDGE[w][0]] = pos;
        last_on[G::EDGE[w][1]] = pos;
        g.ncloses[pos] = 0;
    }
    for (int e = 0; e < M; ++e)
        if (g.complete_x[e]) {
            if (last_on[e] < 0) {
                if (g.capx[e] != 0) return;
            } else {
                int p = last_on[e];
                g.closes[p][g.ncloses[p]++] = e;
            }
        }
    for (int i = 0; i < st.n; ++i) {
        int w = st.placed[i];
        g.nbr_n[w] = 0;
        g.Bx[w] = 4 - G::MQ[x][w];
        g.Ax[w] = -G::GM[x][w];
        for (int j = 0; j < st.n; ++j) {
            int u = st.placed[j];
            if (!st.Q[w][u]) continue;
            int k = g.nbr_n[w]++;
            g.nbr_u[w][k] = u;
            g.nbr_q[w][k] = st.Q[w][u];
            g.nbr_s[w][k] = st.S[w][u];
        }
    }
    std::memset(g.esx, 0, sizeof g.esx);
    std::memset(g.ssx, 0, sizeof g.ssx);
    g.tot = 0;
    g.two = 0;
    g.asg_n = 0;
    oq.reserve(64);
    os.reserve(64);
    g.out_q = &oq;
    g.out_s = &os;
    g.rec(0);
}

// ---------------------------------------------------------------- Lazy Parent Mod49/343 & Lazy sQ-First CD08
template <int M>
static int mod49_343_row(const St<M>& st, int x, const int* s, uint64_t epoch) {
    using G = Geo<M>;
    if (M != 7) return 0;
    int r = st.f7.rank;
    int n = st.n;
    if ((r != 12 && r != 13) || (n - r) < 1) return 0;

    static uint64_t mep = ~uint64_t{0};
    static Mod49State cms;
    if (mep != epoch) {
        mep = epoch;
        int B[kFN * kFN];
        for (int a = 0; a < n; ++a) {
            int ia = st.placed[a];
            for (int b = 0; b < n; ++b) {
                int ib = st.placed[b];
                B[a * kFN + b] = G::C[0][ia][ib] + G::COEFF[0] * st.S[ia][ib];
            }
        }
        build_mod49_state(st.f7, B, kFN, n, cms);
    }
    int c[kFN];
    for (int a = 0; a < n; ++a) {
        int ia = st.placed[a];
        c[a] = G::C[0][x][ia] + G::COEFF[0] * s[ia];
    }
    return check_mod49_343_candidate(cms, c, G::C[0][x][x]);
}

template <int M>
static bool cd08_row(const St<M>& st, int x, const int* q, const int* s, uint64_t epoch) {
    using G = Geo<M>;
    int n = st.n;
    if (n + 1 > kFN) die("cd08 n");
    static uint64_t cep = ~uint64_t{0};
    static Fact cf[4];
    static int cA[4][kFN * kFN];
    static bool cprepared[4], cbuilt[4], cpsd[4], cover[4];
    if (cep != epoch) {
        cep = epoch;
        for (int p = 0; p < 4; ++p) cprepared[p] = false;
    }

    auto prepare_p = [&](int p) {
        for (int a = 0; a < n; ++a) {
            int ia = st.placed[a];
            for (int b = 0; b < n; ++b) {
                int ib = st.placed[b];
                int X = G::KIND[p] ? st.Q[ia][ib] : st.S[ia][ib];
                cA[p][a * kFN + b] = G::C[p][ia][ib] + G::COEFF[p] * X;
            }
        }
        if (try_interval_cholesky_pd(cA[p], kFN, n, cf[p])) {
            cbuilt[p] = true;
            cpsd[p] = true;
            cover[p] = false;
            cprepared[p] = true;
            return;
        }
        int rc = parent_factor(cA[p], kFN, n, cf[p]);
        cbuilt[p] = rc >= 0;
        cpsd[p] = cf[p].psd;
        cover[p] = cf[p].overflow || rc < 0;
        cprepared[p] = true;
    };

    auto border_p = [&](int p, const int* col, int delta) {
        int B[(kFN + 1) * (kFN + 1)];
        int m = n + 1;
        const int* A = cA[p];
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) B[i * m + j] = A[i * kFN + j];
        for (int i = 0; i < n; ++i) B[i * m + n] = B[n * m + i] = col[i];
        B[n * m + n] = delta;
        return psd_weak(B, m, m, G::RMAX[p]);
    };

    // Short-circuit in exact kill-rate order: sQ -> sS -> rS -> rQ, with lazy parent preparation.
    for (int ei = 0; ei < 4; ++ei) {
        int p = kEvalOrder[ei];
        if (!cprepared[p]) prepare_p(p);
        if (cbuilt[p] && !cover[p] && !cpsd[p]) return false;

        int col[kFN];
        int delta = G::C[p][x][x];
        for (int a = 0; a < n; ++a) {
            int ia = st.placed[a];
            int X = G::KIND[p] ? q[ia] : s[ia];
            col[a] = G::C[p][x][ia] + G::COEFF[p] * X;
        }

        int why = 0;
        int iv = (!cbuilt[p] || cover[p] || !cpsd[p]) ? -1 : decide_iv(cf[p], col, delta, G::RMAX[p], why);
        if (iv == 0) {
            if (g_self_audit) {
                bool audit = g_audit_n < 64 || (g_audit_n & 31) == 0;
                ++g_audit_n;
                if (audit && border_p(p, col, delta)) die("interval reject disagreed with exact border");
            }
            if (why == 1) ++g_killed_iv_schur;
            else if (why == 2) ++g_killed_iv_rank;
            else ++g_killed_iv_free;
            return false;
        }
        if (iv == 1) {
            if (g_self_audit) {
                bool audit = g_audit_n < 64 || (g_audit_n & 31) == 0;
                ++g_audit_n;
                if (audit && !border_p(p, col, delta)) die("interval accept disagreed with exact border");
            }
            ++g_accepted_iv_fast;
            continue;
        }
        ++g_fb_bareiss;
        if (!border_p(p, col, delta)) return false;
    }
    return true;
}

// ---------------------------------------------------------------- v3 exact per-row cuts
// Parent data per projector, built lazily once per node (epoch) by exact Bareiss.
struct XNode {
    uint64_t epoch = ~uint64_t{0};
    bool built[4]{};
    XPiv xp[4];
    bool wbuilt = false;
    W15Par w15;
};

template <int M>
static const XPiv& xnode_proj(const St<M>& st, XNode& xn, int p) {
    using G = Geo<M>;
    if (!xn.built[p]) {
        int n = st.n;
        int A[kFN * kFN];
        for (int a = 0; a < n; ++a) {
            int ia = st.placed[a];
            for (int b = 0; b < n; ++b) {
                int ib = st.placed[b];
                int X = G::KIND[p] ? st.Q[ia][ib] : st.S[ia][ib];
                A[a * kFN + b] = G::C[p][ia][ib] + G::COEFF[p] * X;
            }
        }
        xpiv_build(A, kFN, n, xn.xp[p]);
        if (!xn.xp[p].psd) die("v3: parent projector block not PSD");
        xn.built[p] = true;
    }
    return xn.xp[p];
}

template <int M>
static void row_col(const St<M>& st, int p, int x, const int* q, const int* s, int* col,
                    int& delta) {
    using G = Geo<M>;
    for (int a = 0; a < st.n; ++a) {
        int ia = st.placed[a];
        int X = G::KIND[p] ? q[ia] : s[ia];
        col[a] = G::C[p][x][ia] + G::COEFF[p] * X;
    }
    delta = G::C[p][x][x];
}

// Exact cuts on a candidate row that already passed CD08 (PSD + rank cap on all four
// projectors). Applies Corank0_Sq / MsSExactSquare when the row raises a projector to its
// maximal rank, and the W15 Hasse test when it raises M_sS to rank 14 or 15.
template <int M>
V3_EXACT static bool v3_exact_row(const St<M>& st, int x, const int* q, const int* s, uint64_t epoch) {
    using G = Geo<M>;
    if (M != 7) return true;
    static XNode xn;
    if (xn.epoch != epoch) {
        xn.epoch = epoch;
        for (int p = 0; p < 4; ++p) xn.built[p] = false;
        xn.wbuilt = false;
    }
    mpz_t dn;
    mpz_init(dn);
    bool ok = true;
    for (int ei = 0; ei < 4 && ok; ++ei) {
        int p = kEvalOrder[ei];
        bool want_c0 = g_corank0 || (p == 0 && g_msS_exact);
        bool want_h = (p == 0 && g_hasse);
        int rmax = G::RMAX[p];
        if (st.n + 1 < (want_h ? 14 : rmax)) continue;   // rank cannot reach a tested value
        if (!want_c0 && !want_h) continue;
        const XPiv& xp = xnode_proj(st, xn, p);
        bool c0_here = want_c0 && xp.r == rmax - 1;
        bool h_here = want_h && (xp.r == 13 || xp.r == 14);
        if (!c0_here && !h_here) continue;
        int col[kFN], delta;
        row_col(st, p, x, q, s, col, delta);
        border_minor(xp, col, delta, dn);
        int sg = mpz_sgn(dn);
        if (sg < 0) die("v3: negative bordered minor after CD08 accept");
        if (sg == 0) continue;  // rank unchanged: class of the block unchanged
        if (c0_here) {
            bool exact = (p == 0 && g_msS_exact);
            if (!corank0_sq_ok(dn, G::LAM[p], exact)) {
                if (exact) ++g_k_msS;
                else ++g_k_corank0;
                ok = false;
                break;
            }
        }
        if (h_here) {
            if (!xn.wbuilt) {
                w15_parent(xp, xn.w15);
                xn.wbuilt = true;
            }
            i128 v = 0;
            if (!mpz_get_i128(dn, v)) die("v3: W15 minor too large");
            int rc = w15_child(xn.w15, d_as_i64(v));
            if (rc) {
                if (rc == 1) ++g_k_w15_det;
                else if (rc == 2) ++g_k_w15_p2;
                else if (rc == 7) ++g_k_w15_p7;
                else ++g_k_w15_odd;
                ok = false;
                break;
            }
        }
    }
    mpz_clear(dn);
    return ok;
}

// ---------------------------------------------------------------- Roots, Orders & Line-0 Symmetry Group
struct Root {
    int n = 0;
    std::vector<int> orbits, order, Q, S;
};

static std::vector<Root> load_roots(const std::string& path) {
    std::ifstream in(path);
    if (!in) die("cannot open " + path);
    std::vector<std::string> lines;
    std::string s;
    while (std::getline(in, s)) {
        if (!s.empty() && s.back() == '\r') s.pop_back();
        lines.push_back(std::move(s));
    }
    size_t i = 0;
    while (i < lines.size() && lines[i] != "ROOTS") ++i;
    if (i >= lines.size()) die("no ROOTS in " + path);
    ++i;
    std::vector<Root> roots;
    auto next = [&]() -> std::string {
        while (i < lines.size() && (lines[i].empty() || lines[i][0] == '#')) ++i;
        if (i >= lines.size()) return {};
        return lines[i++];
    };
    while (true) {
        std::string h = next();
        if (h.empty()) break;
        Root r;
        r.n = std::stoi(h);
        {
            std::stringstream ss(next());
            int v;
            while (ss >> v) r.orbits.push_back(v);
        }
        int nord = std::stoi(next());
        {
            std::stringstream ss(next());
            int v;
            while (ss >> v) r.order.push_back(v);
        }
        if (static_cast<int>(r.orbits.size()) != r.n || nord != static_cast<int>(r.order.size()))
            die("root header");
        r.Q.resize(r.n * r.n);
        r.S.resize(r.n * r.n);
        for (int a = 0; a < r.n; ++a) {
            std::stringstream ss(next());
            for (int b = 0; b < r.n; ++b) ss >> r.Q[a * r.n + b];
        }
        for (int a = 0; a < r.n; ++a) {
            std::stringstream ss(next());
            for (int b = 0; b < r.n; ++b) ss >> r.S[a * r.n + b];
        }
        roots.push_back(std::move(r));
    }
    return roots;
}

static int cidx7(int a, int b) {
    int idx = 0;
    for (int i = 0; i < a; ++i) idx += (6 - i);
    return idx + (b - a - 1);
}

template <int M>
static std::vector<int> note73() {
    std::vector<std::pair<int, int>> seq, rest;
    uint8_t used[8][8] = {};
    for (int j = 1; j < M; ++j) used[0][j] = 1;
    for (int j = 2; j < M; ++j) {
        seq.push_back({1, j});
        used[1][j] = 1;
    }
    for (int a = 0; a < M; ++a)
        for (int b = a + 1; b < M; ++b)
            if (!used[a][b]) rest.push_back({a, b});
    std::vector<int> order;
    auto emit = [&](int a, int b) {
        int idx = 0;
        for (int i = 0; i < a; ++i) idx += (M - 1 - i);
        idx += b - a - 1;
        order.push_back(2 * idx);
        order.push_back(2 * idx + 1);
    };
    for (auto [a, b] : seq) emit(a, b);
    for (auto [a, b] : rest) emit(a, b);
    return order;
}

static std::vector<int> static_tri_order() {
    std::vector<int> order;
    uint8_t used[7][7] = {};
    auto emit = [&](int a, int b) {
        if (a > b) std::swap(a, b);
        if (used[a][b]) return;
        used[a][b] = 1;
        int c = cidx7(a, b);
        order.push_back(2 * c);
        order.push_back(2 * c + 1);
    };
    const int init_pairs[9][2] = {{1, 2}, {1, 3}, {2, 3}, {1, 4}, {2, 4},
                                  {1, 5}, {2, 5}, {1, 6}, {2, 6}};
    for (int i = 0; i < 9; ++i) emit(init_pairs[i][0], init_pairs[i][1]);
    for (int a = 1; a <= 6; ++a)
        for (int b = a + 1; b <= 6; ++b) emit(a, b);
    return order;
}

static std::vector<int> dyn_tri_after(int x0) {
    int a = Geo<7>::EDGE[x0][0];
    int b = Geo<7>::EDGE[x0][1];
    std::vector<int> order;
    uint8_t used[7][7] = {};
    used[a][b] = 1;
    order.push_back(x0 ^ 1);
    auto emit = [&](int u, int v) {
        if (u > v) std::swap(u, v);
        if (used[u][v]) return;
        used[u][v] = 1;
        int c = cidx7(u, v);
        order.push_back(2 * c);
        order.push_back(2 * c + 1);
    };
    for (int v = 1; v <= 6; ++v) {
        if (v == a || v == b) continue;
        emit(a, v);
        emit(b, v);
    }
    for (int i = 1; i <= 6; ++i)
        for (int j = i + 1; j <= 6; ++j) emit(i, j);
    if (order.size() != 29) die("dyn_tri_after length != 29");
    return order;
}

struct SymElem {
    uint8_t o[42];
    int8_t eta[42];
};

static SymElem build_sym_elem(const int pi[7], int fl) {
    SymElem g;
    int sgn[7];
    for (int i = 0; i < 7; ++i) sgn[i] = ((fl >> i) & 1) ? -1 : 1;
    int c = 0;
    for (int i = 0; i < 7; ++i) {
        for (int j = i + 1; j < 7; ++j, ++c) {
            int a = pi[i], b = pi[j];
            int si = sgn[i], sj = sgn[j];
            int cp, u, v, up, vp;
            if (a < b) {
                cp = cidx7(a, b);
                u = si;
                v = sj;
                up = si;
                vp = -sj;
            } else {
                cp = cidx7(b, a);
                u = sj;
                v = si;
                up = -sj;
                vp = si;
            }
            if (u == v) {
                g.o[2 * c] = static_cast<uint8_t>(2 * cp);
                g.eta[2 * c] = static_cast<int8_t>(u);
            } else {
                g.o[2 * c] = static_cast<uint8_t>(2 * cp + 1);
                g.eta[2 * c] = static_cast<int8_t>(u);
            }
            if (up == vp) {
                g.o[2 * c + 1] = static_cast<uint8_t>(2 * cp);
                g.eta[2 * c + 1] = static_cast<int8_t>(up);
            } else {
                g.o[2 * c + 1] = static_cast<uint8_t>(2 * cp + 1);
                g.eta[2 * c + 1] = static_cast<int8_t>(up);
            }
        }
    }
    return g;
}

static void sym_group_self_test() {
    Geo<7>::init();
    int pi[7] = {0, 1, 2, 3, 4, 5, 6};
    int checked = 0;
    do {
        if ((checked % 73) == 0) {
            int fl = (checked * 19 + 5) & 127;
            SymElem g = build_sym_elem(pi, fl);
            uint8_t seen[42] = {};
            for (int a = 0; a < 42; ++a) {
                if (g.o[a] >= 42 || seen[g.o[a]]) die("sym elem not bijection");
                seen[g.o[a]] = 1;
                if (g.eta[a] != 1 && g.eta[a] != -1) die("sym elem bad eta");
            }
            for (int a = 0; a < 42; ++a)
                for (int b = 0; b < 42; ++b) {
                    if (Geo<7>::MQ[g.o[a]][g.o[b]] != Geo<7>::MQ[a][b]) die("sym MQ mismatch");
                    if (g.eta[a] * g.eta[b] * Geo<7>::GM[g.o[a]][g.o[b]] != Geo<7>::GM[a][b])
                        die("sym GM mismatch");
                }
        }
        ++checked;
    } while (std::next_permutation(pi + 1, pi + 7));
    if (checked != 720) die("sym perm count != 720");
}

static std::vector<SymElem> compute_stab_r0(const St<7>& root) {
    std::vector<SymElem> stab;
    int pi[7] = {0, 1, 2, 3, 4, 5, 6};
    do {
        for (int fl = 0; fl < 128; ++fl) {
            // Fast filter on line-0 orbits 0..11 first.
            uint8_t o12[12];
            int8_t e12[12];
            int s0 = (fl & 1) ? -1 : 1;
            for (int j = 1; j < 7; ++j) {
                int c = j - 1;
                int cp = pi[j] - 1;  // a = 0 < b = pi[j]
                int sj = ((fl >> j) & 1) ? -1 : 1;
                if (s0 == sj) {
                    o12[2 * c] = static_cast<uint8_t>(2 * cp);
                    e12[2 * c] = static_cast<int8_t>(s0);
                    o12[2 * c + 1] = static_cast<uint8_t>(2 * cp + 1);
                    e12[2 * c + 1] = static_cast<int8_t>(s0);
                } else {
                    o12[2 * c] = static_cast<uint8_t>(2 * cp + 1);
                    e12[2 * c] = static_cast<int8_t>(s0);
                    o12[2 * c + 1] = static_cast<uint8_t>(2 * cp);
                    e12[2 * c + 1] = static_cast<int8_t>(s0);
                }
            }
            bool ok = true;
            for (int i = 0; i < 12 && ok; ++i) {
                int oi = o12[i];
                for (int j = i + 1; j < 12; ++j) {
                    int oj = o12[j];
                    if (root.Q[oi][oj] != root.Q[i][j]) {
                        ok = false;
                        break;
                    }
                    if (e12[i] * e12[j] * root.S[oi][oj] != root.S[i][j]) {
                        ok = false;
                        break;
                    }
                }
            }
            if (ok) stab.push_back(build_sym_elem(pi, fl));
        }
    } while (std::next_permutation(pi + 1, pi + 7));
    return stab;
}

struct ChildRow {
    std::vector<int> q;
    std::vector<int> s;
};

static std::vector<ChildRow> reduce_by(const std::vector<ChildRow>& children,
                                       const std::vector<const SymElem*>& M_sub,
                                       const int* placed, int n, int x) {
    if (children.empty() || M_sub.size() <= 1) return children;
    std::vector<ChildRow> out;
    out.reserve(children.size());
    std::set<std::array<int8_t, 84>> seen;
    for (const auto& ch : children) {
        std::array<int8_t, 84> best{};
        bool has_best = false;
        for (const SymElem* gp : M_sub) {
            std::array<int8_t, 84> key{};
            int ex = gp->eta[x];
            for (int i = 0; i < n; ++i) {
                int w = placed[i];
                int gw = gp->o[w];
                key[gw] = static_cast<int8_t>(ch.q[w]);
                key[42 + gw] = static_cast<int8_t>(ex * gp->eta[w] * ch.s[w]);
            }
            if (!has_best || key < best) {
                best = key;
                has_best = true;
            }
        }
        if (seen.insert(best).second) out.push_back(ch);
    }
    return out;
}

// ---------------------------------------------------------------- Search Engine
struct Walk {
    uint64_t nodes = 0, survivors = 0, hash = 0;
    int maxd = 0;
    uint64_t hist[8]{};
};

template <int M>
static bool l345_extend(const St<M>& st, int x, const int* q, const int* s) {
    using G = Geo<M>;
    constexpr int star = G::PER;
    constexpr int rowtot = G::PER;
    int esx[M] = {};
    int ssx[M] = {};
    int rowsx = 0;
    bool has2x = false;
    for (int i = 0; i < st.n; ++i) {
        int w = st.placed[i];
        int qw = q[w];
        int sw = s[w];
        rowsx += qw;
        if (qw == 2) has2x = true;
        if (qw) {
            for (int t = 0; t < 2; ++t) {
                int e = G::EDGE[w][t];
                esx[e] += qw;
                ssx[e] += G::GV[e][w] * sw;
            }
        }
    }
    int unpl[M];
    // L3 + L4 (for x across all lines e = 0..M-1)
    for (int e = 0; e < M; ++e) {
        int capx = 4 - 2 * G::E[e][x];
        int need = capx - esx[e];
        if (std::abs(ssx[e]) > need) return false;  // L3
        unpl[e] = star - st.ecount[e] - G::E[e][x];
        int sup = unpl[e] + ((unpl[e] > 0 && !has2x) ? 1 : 0);
        if (need > sup) return false;  // L4 (x)
    }
    // L3 + L4 (for each w in I and each e in edges[x])
    int ex0 = G::EDGE[x][0], ex1 = G::EDGE[x][1];
    for (int i = 0; i < st.n; ++i) {
        int w = st.placed[i];
        int qw = q[w];
        int sw = s[w];
        bool h2 = (st.has2[w] != 0) || (qw == 2);
        for (int t = 0; t < 2; ++t) {
            int e = (t == 0) ? ex0 : ex1;
            int need = (4 - 2 * G::E[e][w]) - st.esum[w][e] - qw;
            int nss = st.ssum[w][e] + G::GV[e][x] * sw;
            if (std::abs(nss) > need) return false;  // L3 (w)
            int sup = unpl[e] + ((unpl[e] > 0 && !h2) ? 1 : 0);
            if (need > sup) return false;  // L4 (w)
        }
    }
    // L5 (for pairs (x, w) and (w, w2) with q[w] > 0)
    int Rx = rowtot - rowsx;
    int Rw_arr[kCap];
    uint8_t h2_arr[kCap];
    for (int i = 0; i < st.n; ++i) {
        int w = st.placed[i];
        int qw = q[w];
        Rw_arr[i] = rowtot - st.rows[w] - qw;
        h2_arr[i] = static_cast<uint8_t>((st.has2[w] != 0) || (qw == 2));
    }
    for (int i = 0; i < st.n; ++i) {
        int w = st.placed[i];
        int qw = q[w];
        int dot = 0;
        for (int j = 0; j < st.n; ++j) {
            int v = st.placed[j];
            int qv = q[v];
            if (qv && st.Q[v][w]) dot += qv * st.Q[v][w];
        }
        int dq = 4 - G::MQ[x][w] - qw - dot;
        int bnd = std::min(Rx + (h2_arr[i] ? 0 : 2), Rw_arr[i] + (has2x ? 0 : 2));
        if (dq > bnd) return false;
    }
    for (int i = 0; i < st.n; ++i) {
        int w = st.placed[i];
        int qw = q[w];
        if (qw <= 0) continue;
        int Rw = Rw_arr[i];
        bool h2w = h2_arr[i] != 0;
        for (int j = 0; j < st.n; ++j) {
            if (j == i) continue;
            int w2 = st.placed[j];
            int dq = st.dQ[w][w2] - qw * q[w2];
            int bnd = std::min(Rw + (h2_arr[j] ? 0 : 2), Rw_arr[j] + (h2w ? 0 : 2));
            if (dq > bnd) return false;
        }
    }
    return true;
}

static int g_expand_skip = 0;  // experiment: 1 laws/l345, 2 f7, 4 mod49, 8 cd08+exact, 16 exact
template <int M>
static std::vector<ChildRow> expand_orbit(const St<M>& st, int x, int mode_id, const HierCfg& hier,
                                          uint64_t node_epoch) {
    std::vector<std::vector<int>> oq, os;
    auto te0 = std::chrono::steady_clock::now();
    enumerate_rows(st, x, mode_id, hier, oq, os);
    auto te1 = std::chrono::steady_clock::now();
    g_us_enum += std::chrono::duration_cast<std::chrono::microseconds>(te1 - te0).count();
    g_raw_cands += oq.size();

    std::vector<int> acc_i;
    auto tf0 = std::chrono::steady_clock::now();
    for (size_t i = 0; i < oq.size(); ++i) {
        const int sk = g_expand_skip;
        if (!(sk & 1) && mode_id >= MODE_III && !l345_extend(st, x, oq[i].data(), os[i].data())) {
            ++g_killed_laws;
            continue;
        }
        if (!(sk & 1) && !laws_extend(st, x, oq[i].data(), mode_id, hier)) {
            ++g_killed_laws;
            continue;
        }
        if (!(sk & 2) && mode_id >= MODE_II && !st.extend_f7_copy_ok(x, os[i].data())) {
            ++g_killed_f7;
            continue;
        }
        if (!(sk & 4) && mode_id >= MODE_III && M == 7) {
            int mrc = mod49_343_row(st, x, os[i].data(), node_epoch);
            if (mrc == 1) {
                ++g_killed_leg49;
                continue;
            }
            if (mrc == 2) {
                ++g_killed_val7;
                continue;
            }
        }
        if (!(sk & 8) && !cd08_row(st, x, oq[i].data(), os[i].data(), node_epoch)) continue;
        if (!(sk & 24) && mode_id == MODE_D1 && !v3_exact_row(st, x, oq[i].data(), os[i].data(), node_epoch))
            continue;
        acc_i.push_back(static_cast<int>(i));
    }
    auto tf1 = std::chrono::steady_clock::now();
    g_us_filt += std::chrono::duration_cast<std::chrono::microseconds>(tf1 - tf0).count();

    std::sort(acc_i.begin(), acc_i.end(), [&](int a, int b) {
        for (int i = 0; i < st.n; ++i) {
            int u = st.placed[i];
            if (oq[a][u] != oq[b][u]) return oq[a][u] < oq[b][u];
            if (os[a][u] != os[b][u]) return os[a][u] < os[b][u];
        }
        return false;
    });
    std::vector<ChildRow> out;
    out.reserve(acc_i.size());
    for (int id : acc_i) out.push_back(ChildRow{std::move(oq[id]), std::move(os[id])});
    return out;
}

// ---------------------------------------------------------------- v3 Sylvester2_Mate
// At a node whose next two orbits in the order are a mate pair (x, x^1) and where M_sQ or M_sS
// has rank r_max - 2 = 13, a row for x is kept only if some row for x^1 completes the pair:
//   D * det(M_{piv+x+y}) = Dx*Dy - beta^2  (ConwayLattice.Corank0SqBridge.sylvester_border2_det)
// with det >= 0 and, when det > 0 (rank 15 = r_max), Corank0_Sq / MsSExactSquare / W15 on det.
// Rows for x^1 are the carried rows (full filter chain at the parent node) extended directly
// by (qxy, sxy) in {(0,0), (1,+1), (1,-1)} (only (0,0) when hier.tier >= 2) and filtered by
// line caps / L3 / completion and (U)/(S) bounds.
// Experiment bits:
// 2048    = pair PSD / rank-cap test also when the parent rank is not r_max - 2;
// 1 << 19 = skip US_xw and US_yw for qxy=1 in the D2->D3 lookahead (pure relaxation: matches
//           v5b R-lines bit for bit across all strata; those dead D3 leaves still die at D3->D4).
static constexpr int kSylvDefault = 2048 | (1 << 19);
static int g_sylv_mask = kSylvDefault;
static uint64_t g_dbg_node = 0;
static bool g_dbg = false;  // experiment bits (hypothesis selection), default 0

// Fraction-free Gauss-Jordan on [M | I] (M positive definite, n <= kFN): returns false on
// int128 overflow. On success adj = adj(M) and det = det(M).
V3_EXACT static bool adj_i128(const i128 Min[kFN][kFN], int n, i128 adj[kFN][kFN], i128& det) {
    i128 a[kFN][2 * kFN];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < 2 * n; ++j) a[i][j] = (j < n) ? Min[i][j] : (j - n == i ? 1 : 0);
    i128 prev = 1;
    for (int k = 0; k < n; ++k) {
        i128 p = a[k][k];
        if (p <= 0) die("adj_i128: nonpositive pivot");
        for (int i = 0; i < n; ++i) {
            if (i == k) continue;
            i128 f = a[i][k];
            for (int j = 0; j < 2 * n; ++j) {
                if (j == k) continue;
                i128 u;
                if (!elim_ff(p, a[i][j], f, a[k][j], prev, u)) return false;
                a[i][j] = u;
            }
            a[i][k] = 0;
        }
        prev = p;
    }
    det = prev;
    for (int i = 0; i < n; ++i) {
        if (a[i][i] != det) die("adj_i128: diagonal != det");
        for (int j = 0; j < n; ++j) adj[i][j] = a[i][n + j];
    }
    return true;
}

struct SylvProj {
    bool on = false, full = false;
    int p = 0, r = 0, rmax = 0;
    int pivl[kFN]{};  // local (placed-index) pivot rows
    i128 D = 0;
    i128 A[kFN][kFN]{};
    XPiv xp;
    W15Par w15;  // rank-13 parent data (sS only)
};

static inline bool mul3(i128 a, i128 b, i128& o) { return mul_i(a, b, o); }

// returns 0 ok, 1 overflow
V3_EXACT static int dotA(const SylvProj& sp, const int* cu, const int* cv, i128& out) {
    // out = cu^T A cv over pivot coordinates
    i128 acc = 0;
    for (int i = 0; i < sp.r; ++i) {
        i128 t = 0;
        for (int j = 0; j < sp.r; ++j) {
            i128 m;
            if (!mul3(sp.A[i][j], cv[j], m) || !add_i(t, m, t)) return 1;
        }
        i128 m;
        if (!mul3(t, cu[i], m) || !add_i(acc, m, acc)) return 1;
    }
    out = acc;
    return 0;
}

static void mpz_from(mpz_t z, i128 v) { mpz_set_i128(z, v); }

// Pair test on one projector with precomputed Dx, Dy, and Acy = A * cy.
V3_EXACT static bool sylv_pair_ok(SylvProj& sp, const int* cx, i128 Dx, const i128* Acy, i128 Dy,
                                  int exy, mpz_t t1, mpz_t t2, mpz_t t3) {
    if (Dx < 0 || Dy < 0) return false;
    i128 qxy = 0;
    for (int i = 0; i < sp.r; ++i) {
        i128 m;
        if (!mul3(Acy[i], cx[i], m) || !add_i(qxy, m, qxy))
            die("sylv: int128 overflow in precomputed adjugate form");
    }
    i128 B = 0, m = 0;
    if (!mul3(sp.D, exy, m) || !add_i(m, -qxy, B)) die("sylv: overflow beta");
    // N = Dx*Dy - B^2 in GMP
    mpz_from(t1, Dx);
    mpz_from(t2, Dy);
    mpz_mul(t1, t1, t2);
    mpz_from(t2, B);
    mpz_mul(t2, t2, t2);
    mpz_sub(t1, t1, t2);
    if (g_dbg) {
        char buf[256];
        std::snprintf(buf, sizeof buf, "  P%d D=%lld Dx=%lld Dy=%lld B=%lld ", sp.p, (long long)sp.D,
                      (long long)Dx, (long long)Dy, (long long)B);
        std::fputs(buf, stdout);
        gmp_printf("N=%Zd\n", t1);
    }
    if (mpz_sgn(t1) < 0) return false;
    if (mpz_sgn(t1) == 0) return true;
    if (sp.r >= sp.rmax - 1) return false;  // rank cap: r + 2 > r_max
    if (!sp.full) return true;
    mpz_from(t2, sp.D);
    mpz_tdiv_qr(t3, t2, t1, t2);
    if (mpz_sgn(t2) != 0) die("sylv: D does not divide N");
    // t3 = det of the rank-15 block
    bool msS = (sp.p == 0 && g_msS_exact);
    bool skip_c0 = (g_sylv_mask & 8) || ((g_sylv_mask & 512) && sp.p == 1) ||
                   ((g_sylv_mask & 1024) && sp.p == 0);
    if ((g_corank0 || msS) && !skip_c0) {
        if (!corank0_sq_ok(t3, Geo<7>::LAM[sp.p], msS)) return false;
    }
    if (sp.p == 0 && g_hasse && !(g_sylv_mask & 16)) {
        i128 d15 = 0;
        if (!mpz_get_i128(t3, d15)) die("sylv: det too large");
        i128 d14 = Dx > 0 ? Dx : Dy;
        int64_t D14 = d_as_i64(d14), D15 = d_as_i64(d15);
        {
            u64 sq = isqrt64(static_cast<u64>(D15));
            if (sq * sq != static_cast<u64>(D15)) return false;  // W15 det class d = 1
        }
        const W15Par& wp = sp.w15;
        ++g_w15_checks;
        std::vector<u64> pr = wp.primes;
        std::vector<int> pv(wp.pi.begin(), wp.pi.end());
        auto add_primes = [&](int64_t v) {
            if (g_hasse < 2) return;
            std::vector<std::pair<u64, int>> f;
            if (!factor64(static_cast<u64>(v), f)) ++g_unfactored;
            for (auto [p, e] : f) {
                if (p == 2 || !(e & 1)) continue;
                if (std::find(pr.begin(), pr.end(), p) != pr.end()) continue;
                pr.push_back(p);
                pv.push_back(1);
            }
        };
        add_primes(D14);
        add_primes(D15);
        for (size_t i = 0; i < pr.size(); ++i) {
            u64 p = pr[i];
            int v = pv[i] * hilb(wp.Dr, -D14, p) * hilb(D14, -D15, p);
            if (v != w15_target(p)) return false;
        }
    }
    return true;
}


template <int M>
V3_EXACT static std::vector<ChildRow> sylv_filter(const St<M>& st, int x, std::vector<ChildRow> children,
                                         int mode_id, const HierCfg& hier, uint64_t node_epoch) {
    using G = Geo<M>;
    if (M != 7 || children.empty()) return children;
    int y = x ^ 1;
    int n = st.n;
    SylvProj sp[2];
    bool any = false;
    const int projs[2] = {1, 0};  // sQ, sS
    for (int t = 0; t < 2; ++t) {
        int p = projs[t];
        SylvProj& s = sp[t];
        s.p = p;
        int A[kFN * kFN];
        for (int a = 0; a < n; ++a)
            for (int b = 0; b < n; ++b) {
                int ia = st.placed[a], ib = st.placed[b];
                int X = G::KIND[p] ? st.Q[ia][ib] : st.S[ia][ib];
                A[a * kFN + b] = G::C[p][ia][ib] + G::COEFF[p] * X;
            }
        xpiv_build(A, kFN, n, s.xp);
        if (!s.xp.psd) die("sylv: parent not PSD");
        if ((g_sylv_mask & 128) && p == 1) continue;
        if ((g_sylv_mask & 256) && p == 0) continue;
        s.full = (s.xp.r == G::RMAX[p] - 2);
        s.rmax = G::RMAX[p];
        if (!s.full && !((g_sylv_mask & 2048) && s.xp.r >= 1)) continue;
        if (s.xp.big) die("sylv: parent overflow");
        s.on = true;
        any = true;
        s.r = s.xp.r;
        i128 Mp[kFN][kFN];
        for (int i = 0; i < s.r; ++i) {
            s.pivl[i] = s.xp.perm[i];
            for (int j = 0; j < s.r; ++j) Mp[i][j] = A[s.xp.perm[i] * kFN + s.xp.perm[j]];
        }
        if (!adj_i128(Mp, s.r, s.A, s.D)) die("sylv: adjugate overflow");
        if (s.D != s.xp.D[s.r]) die("sylv: adjugate det != Bareiss det");
        if (p == 0 && g_hasse && s.full) w15_parent(s.xp, s.w15);
    }
    if (!any) return children;

    // carried rows for y at the parent node
    std::vector<ChildRow> carried;
    if (g_sylv_mask & 1) {
        std::vector<std::vector<int>> oq, os;
        enumerate_rows(st, y, mode_id, hier, oq, os);
        for (size_t i = 0; i < oq.size(); ++i) carried.push_back(ChildRow{oq[i], os[i]});
    } else {
        g_expand_skip = (g_sylv_mask >> 12) & 31;
        carried = expand_orbit(st, y, mode_id, hier, node_epoch);
        g_expand_skip = 0;
    }
    // Direct carried-row Sylvester filter: iterate carried y-rows once and extend by
    // (qxy, sxy) in {(0,0), (1,+1), (1,-1)} (only (0,0) when hier.tier >= 2).
    const int ex0 = G::EDGE[x][0], ex1 = G::EDGE[x][1];
    if (G::EDGE[y][0] != ex0 || G::EDGE[y][1] != ex1) die("sylv: mate edge mismatch");
    const int qmax_xy = (mode_id == MODE_D1 && M == 7 && y >= 12 && hier.tier >= 2) ? 0 : 1;
    const bool skip_us_xy_w = (g_sylv_mask & (1 << 19)) != 0;
    const bool use_l3 = (mode_id >= MODE_III);
    const int capy_ex0 = 4 - 2 * G::E[ex0][y];
    const int capy_ex1 = 4 - 2 * G::E[ex1][y];
    const bool close_ex0 = (st.ecount[ex0] + 2 == G::PER);
    const bool close_ex1 = (st.ecount[ex1] + 2 == G::PER);
    const int gvx0 = G::GV[ex0][x], gvx1 = G::GV[ex1][x];
    const int gvy0 = G::GV[ex0][y], gvy1 = G::GV[ex1][y];
    int capw_ex0[kCap], capw_ex1[kCap];
    for (int a = 0; a < n; ++a) {
        int w = st.placed[a];
        capw_ex0[a] = 4 - 2 * G::E[ex0][w];
        capw_ex1[a] = 4 - 2 * G::E[ex1][w];
    }

    struct CarPre {
        int sum_q = 0;
        int es0 = 0, ss0 = 0, es1 = 0, ss1 = 0;
        int q[kCap]{};
        int s[kCap]{};
        i128 Acy[2][kFN]{};
        i128 Dy[2]{};
    };
    std::vector<CarPre> cpre(carried.size());
    for (size_t ci = 0; ci < carried.size(); ++ci) {
        CarPre& cp = cpre[ci];
        for (int a = 0; a < n; ++a) {
            int u = st.placed[a];
            int qu = carried[ci].q[u], su = carried[ci].s[u];
            cp.q[a] = qu;
            cp.s[a] = su;
            cp.sum_q += qu;
            if (G::E[ex0][u]) { cp.es0 += qu; cp.ss0 += G::GV[ex0][u] * su; }
            if (G::E[ex1][u]) { cp.es1 += qu; cp.ss1 += G::GV[ex1][u] * su; }
        }
        for (int t = 0; t < 2; ++t) {
            if (!sp[t].on) continue;
            int p = sp[t].p;
            int cy[kFN];
            for (int k = 0; k < sp[t].r; ++k) {
                int ia = st.placed[sp[t].pivl[k]];
                int Xy = G::KIND[p] ? carried[ci].q[ia] : carried[ci].s[ia];
                cy[k] = G::C[p][y][ia] + G::COEFF[p] * Xy;
            }
            for (int i = 0; i < sp[t].r; ++i) {
                i128 acc = 0;
                for (int j = 0; j < sp[t].r; ++j) {
                    i128 m;
                    if (!mul3(sp[t].A[i][j], cy[j], m) || !add_i(acc, m, acc))
                        die("sylv: overflow Acy");
                }
                cp.Acy[t][i] = acc;
            }
            i128 qy = 0, m = 0;
            for (int i = 0; i < sp[t].r; ++i) {
                if (!mul3(cp.Acy[t][i], cy[i], m) || !add_i(qy, m, qy)) die("sylv: overflow qy");
            }
            if (!mul3(sp[t].D, G::C[p][y][y], m) || !add_i(m, -qy, cp.Dy[t])) die("sylv: overflow Dy");
        }
    }

    mpz_t t1, t2, t3;
    mpz_init(t1);
    mpz_init(t2);
    mpz_init(t3);
    std::vector<ChildRow> out;
    out.reserve(children.size());
    for (auto& ch : children) {
        int qx[kCap], sx[kCap];
        int sum_qx = 0;
        int esx0 = 0, ssx0 = 0, esx1 = 0, ssx1 = 0;
        for (int a = 0; a < n; ++a) {
            int u = st.placed[a];
            qx[a] = ch.q[u];
            sx[a] = ch.s[u];
            sum_qx += qx[a];
            if (G::E[ex0][u]) { esx0 += qx[a]; ssx0 += G::GV[ex0][u] * sx[a]; }
            if (G::E[ex1][u]) { esx1 += qx[a]; ssx1 += G::GV[ex1][u] * sx[a]; }
        }
        int cx_p[2][kFN]{};
        i128 Dx_p[2]{};
        for (int t = 0; t < 2; ++t) {
            if (!sp[t].on) continue;
            int p = sp[t].p;
            for (int k = 0; k < sp[t].r; ++k) {
                int ia = st.placed[sp[t].pivl[k]];
                int Xx = G::KIND[p] ? ch.q[ia] : ch.s[ia];
                cx_p[t][k] = G::C[p][x][ia] + G::COEFF[p] * Xx;
            }
            i128 qx_f = 0, m = 0;
            if (dotA(sp[t], cx_p[t], cx_p[t], qx_f)) die("sylv: overflow qx");
            if (!mul3(sp[t].D, G::C[p][x][x], m) || !add_i(m, -qx_f, Dx_p[t])) die("sylv: overflow Dx");
        }
        int dqxw[kCap], rsxw[kCap];
        if (!skip_us_xy_w) {
            for (int a = 0; a < n; ++a) {
                int w = st.placed[a];
                int dq = 4 - G::MQ[x][w] - qx[a];
                int rs = -G::GM[x][w] - sx[a];
                for (int b = 0; b < n; ++b) {
                    if (qx[b]) {
                        int u = st.placed[b];
                        dq -= qx[b] * st.Q[u][w];
                        rs -= sx[b] * st.S[u][w];
                    }
                }
                dqxw[a] = dq;
                rsxw[a] = rs;
            }
        }

        bool found = false;
        for (size_t ci = 0; ci < carried.size() && !found; ++ci) {
            const CarPre& cp = cpre[ci];
            bool w_ok = true;
            for (int a = 0; a < n; ++a) {
                int w = st.placed[a];
                int nes0 = st.esum[w][ex0] + qx[a] + cp.q[a];
                int nss0 = st.ssum[w][ex0] + gvx0 * sx[a] + gvy0 * cp.s[a];
                if (nes0 > capw_ex0[a]) { w_ok = false; break; }
                if (close_ex0) {
                    if (nes0 != capw_ex0[a] || nss0 != 0) { w_ok = false; break; }
                } else if (use_l3 && std::abs(nss0) > capw_ex0[a] - nes0) { w_ok = false; break; }
                int nes1 = st.esum[w][ex1] + qx[a] + cp.q[a];
                int nss1 = st.ssum[w][ex1] + gvx1 * sx[a] + gvy1 * cp.s[a];
                if (nes1 > capw_ex1[a]) { w_ok = false; break; }
                if (close_ex1) {
                    if (nes1 != capw_ex1[a] || nss1 != 0) { w_ok = false; break; }
                } else if (use_l3 && std::abs(nss1) > capw_ex1[a] - nes1) { w_ok = false; break; }
            }
            if (!w_ok) continue;

            bool ww_ok = true;
            for (int a = 0; a < n && ww_ok; ++a) {
                if (!qx[a] && !cp.q[a]) continue;
                int w1 = st.placed[a];
                for (int b = a + 1; b < n; ++b) {
                    int dq = st.dQ[w1][st.placed[b]] - qx[a] * qx[b] - cp.q[a] * cp.q[b];
                    int rs = st.rS[w1][st.placed[b]] - sx[a] * sx[b] - cp.s[a] * cp.s[b];
                    if (dq < std::abs(rs) || ((dq - rs) & 1)) { ww_ok = false; break; }
                }
            }
            if (!ww_ok) continue;

            int dotq_xy = 0, dots_xy = 0;
            for (int a = 0; a < n; ++a) {
                dotq_xy += qx[a] * cp.q[a];
                dots_xy += sx[a] * cp.s[a];
            }
            int dqyw[kCap], rsyw[kCap];
            bool computed_yw = false;

            for (int qq = 0; qq <= qmax_xy && !found; ++qq) {
                if (sum_qx + qq > G::PER || cp.sum_q + qq > G::PER) continue;
                for (int ss = (qq ? -1 : 0); ss <= (qq ? 1 : 0) && !found; ss += 2) {
                    ++g_sylv_pairs;
                    int dq_yx = 4 - G::MQ[y][x] - qq - dotq_xy;
                    int rs_yx = -G::GM[y][x] - ss - dots_xy;
                    if (dq_yx < std::abs(rs_yx) || ((dq_yx - rs_yx) & 1)) { if (!qq) break; continue; }
                    {
                        int nes0 = esx0 + qq, nss0 = ssx0 + gvy0 * ss;
                        if (nes0 > capy_ex0) { if (!qq) break; continue; }
                        if (close_ex0) { if (nes0 != capy_ex0 || nss0 != 0) { if (!qq) break; continue; } }
                        else if (use_l3 && std::abs(nss0) > capy_ex0 - nes0) { if (!qq) break; continue; }
                        int nes1 = esx1 + qq, nss1 = ssx1 + gvy1 * ss;
                        if (nes1 > capy_ex1) { if (!qq) break; continue; }
                        if (close_ex1) { if (nes1 != capy_ex1 || nss1 != 0) { if (!qq) break; continue; } }
                        else if (use_l3 && std::abs(nss1) > capy_ex1 - nes1) { if (!qq) break; continue; }
                    }
                    {
                        int nes0 = cp.es0 + qq, nss0 = cp.ss0 + gvx0 * ss;
                        if (nes0 > capy_ex0) { if (!qq) break; continue; }
                        if (close_ex0) { if (nes0 != capy_ex0 || nss0 != 0) { if (!qq) break; continue; } }
                        else if (use_l3 && std::abs(nss0) > capy_ex0 - nes0) { if (!qq) break; continue; }
                        int nes1 = cp.es1 + qq, nss1 = cp.ss1 + gvx1 * ss;
                        if (nes1 > capy_ex1) { if (!qq) break; continue; }
                        if (close_ex1) { if (nes1 != capy_ex1 || nss1 != 0) { if (!qq) break; continue; } }
                        else if (use_l3 && std::abs(nss1) > capy_ex1 - nes1) { if (!qq) break; continue; }
                    }
                    if (!skip_us_xy_w && qq) {
                        bool xyw_ok = true;
                        for (int a = 0; a < n; ++a) {
                            if (cp.q[a]) {
                                int dq = dqxw[a] - cp.q[a];
                                int rs = rsxw[a] - ss * cp.s[a];
                                if (dq < std::abs(rs) || ((dq - rs) & 1)) { xyw_ok = false; break; }
                            }
                        }
                        if (!xyw_ok) continue;
                        if (!computed_yw) {
                            for (int a = 0; a < n; ++a) {
                                int w = st.placed[a];
                                int dq = 4 - G::MQ[y][w] - cp.q[a];
                                int rs = -G::GM[y][w] - cp.s[a];
                                for (int b = 0; b < n; ++b) {
                                    if (cp.q[b]) {
                                        int u = st.placed[b];
                                        dq -= cp.q[b] * st.Q[u][w];
                                        rs -= cp.s[b] * st.S[u][w];
                                    }
                                }
                                dqyw[a] = dq;
                                rsyw[a] = rs;
                            }
                            computed_yw = true;
                        }
                        for (int a = 0; a < n; ++a) {
                            if (qx[a]) {
                                int dq = dqyw[a] - qx[a];
                                int rs = rsyw[a] - ss * sx[a];
                                if (dq < std::abs(rs) || ((dq - rs) & 1)) { xyw_ok = false; break; }
                            }
                        }
                        if (!xyw_ok) continue;
                    }
                    bool ok = true;
                    for (int t = 0; t < 2 && ok; ++t) {
                        SylvProj& s = sp[t];
                        if (!s.on) continue;
                        int p = s.p;
                        int Xxy = G::KIND[p] ? qq : ss;
                        int exy = G::C[p][x][y] + G::COEFF[p] * Xxy;
                        if (!sylv_pair_ok(s, cx_p[t], Dx_p[t], cp.Acy[t], cp.Dy[t], exy, t1, t2, t3))
                            ok = false;
                    }
                    if (ok) found = true;
                    if (!qq) break;
                }
            }
        }
        if (g_dbg) {
            std::printf(" XROW found=%d ncarried=%zu row:", (int)found, carried.size());
            for (int a = 0; a < n; ++a) std::printf(" %d/%d", ch.q[st.placed[a]], ch.s[st.placed[a]]);
            std::printf("\n");
        }
        if (found) out.push_back(std::move(ch));
        else ++g_k_sylv;
    }
    mpz_clear(t1);
    mpz_clear(t2);
    mpz_clear(t3);
    return out;
}

template <int M>
static Walk search_root(const Root& rt, int mode_id, const std::string& order_name,
                        const std::vector<int>& fixed_order, int max_depth, uint64_t node_cap) {
    St<M> root;
    root.load_dense(rt.orbits.data(), rt.n, rt.Q.data(), rt.S.data());
    Walk w;
    if (mode_id >= MODE_II && !root.attach_f7(true)) {
        w.nodes = 1;
        w.hist[0] = 1;
        w.hash = mix64(1);
        return w;
    }

    // Root-level Leg49 + Rank2_49 + Val7_Odd check in modes III & D1 (for m=7).
    if (mode_id >= MODE_III && M == 7 && (root.f7.rank == 12 || root.f7.rank == 13)) {
        int n = root.n;
        int B[kFN * kFN];
        for (int a = 0; a < n; ++a) {
            int ia = root.placed[a];
            for (int b = 0; b < n; ++b) {
                int ib = root.placed[b];
                B[a * kFN + b] = Geo<M>::C[0][ia][ib] + Geo<M>::COEFF[0] * root.S[ia][ib];
            }
        }
        Mod49State rms;
        build_mod49_state(root.f7, B, kFN, n, rms);
        int rrc = check_mod49_343_matrix(rms, true);
        if (rrc != 0) {
            if (rrc == 1) ++g_killed_leg49;
            else ++g_killed_val7;
            w.nodes = 0;
            w.hash = mix64(1);
            return w;
        }
    }

    HierCfg hier;
    if (mode_id == MODE_D1 && M == 7) hier = compute_hier(root);

    bool is_r0_12 = (M == 7 && rt.n == 12);
    for (int i = 0; i < 12 && is_r0_12; ++i)
        if (rt.orbits[i] != i) is_r0_12 = false;
    bool use_d1_sym = (order_name == "d1" && is_r0_12);

    std::vector<int> order = fixed_order;
    std::vector<SymElem> stab0;
    int d1_x0 = -1;
    if (use_d1_sym) {
        stab0 = compute_stab_r0(root);
        order.assign(30, -1);
    }

    std::vector<std::pair<St<M>*, int>> stack;
    stack.push_back({new St<M>(root), 0});
    while (!stack.empty()) {
        if (node_cap && w.nodes >= node_cap) {
            for (auto& it : stack) delete it.first;
            stack.clear();
            break;
        }
        St<M>* st = stack.back().first;
        int d = stack.back().second;
        stack.pop_back();
        ++w.nodes;
        g_dbg = (g_dbg_node && w.nodes == g_dbg_node);
        uint64_t node_epoch = ++g_cd08_epoch;
        if (d > w.maxd) w.maxd = d;
        if (d < 8) ++w.hist[d];

        int xorb = -1;
        std::vector<ChildRow> children;

        if (use_d1_sym && d == 0) {
            if (max_depth <= 0 || d < max_depth) {
                std::vector<int> tri = static_tri_order();
                uint8_t orb_seen[42] = {};
                std::vector<std::pair<int, int>> reps;
                int max_sx = -1;
                for (int cand_x : tri) {
                    if (orb_seen[cand_x]) continue;
                    int sx = 0;
                    for (const auto& g : stab0) {
                        orb_seen[g.o[cand_x]] = 1;
                        if (g.o[cand_x] == cand_x) ++sx;
                    }
                    reps.push_back({cand_x, sx});
                    if (sx > max_sx) max_sx = sx;
                }
                std::vector<int> cands;
                for (auto [cand_x, sx] : reps) {
                    if (sx == max_sx) {
                        cands.push_back(cand_x);
                        if (cands.size() == 6) break;
                    }
                }
                bool has_best = false;
                size_t best_cnt = 0;
                int best_x = cands[0];
                std::vector<ChildRow> best_ch;
                for (int cand_x : cands) {
                    std::vector<ChildRow> raw_ch =
                        expand_orbit(*st, cand_x, mode_id, hier, node_epoch);
                    std::vector<const SymElem*> M0;
                    for (const auto& g : stab0)
                        if (g.o[cand_x] == cand_x) M0.push_back(&g);
                    std::vector<ChildRow> red_ch =
                        reduce_by(raw_ch, M0, st->placed, st->n, cand_x);
                    if (red_ch.empty()) {
                        best_x = cand_x;
                        best_ch.clear();
                        has_best = true;
                        break;
                    }
                    if (!has_best || red_ch.size() < best_cnt) {
                        best_x = cand_x;
                        best_cnt = red_ch.size();
                        best_ch = std::move(red_ch);
                        has_best = true;
                    }
                }
                d1_x0 = best_x;
                xorb = d1_x0;
                children = std::move(best_ch);
                std::vector<int> tail = dyn_tri_after(d1_x0);
                order.clear();
                order.push_back(d1_x0);
                for (int o : tail) order.push_back(o);
            }
        } else if (use_d1_sym && d == 1) {
            xorb = (d < static_cast<int>(order.size())) ? order[d] : -1;
            if (d < static_cast<int>(order.size()) && (max_depth <= 0 || d < max_depth)) {
                int x1 = order[1];
                std::vector<ChildRow> raw_ch = expand_orbit(*st, x1, mode_id, hier, node_epoch);
                std::vector<const SymElem*> M1;
                for (const auto& g : stab0) {
                    if (g.o[d1_x0] != d1_x0) continue;
                    if (g.o[x1] != x1) continue;
                    bool ok = true;
                    int ex0 = g.eta[d1_x0];
                    for (int ww = 0; ww < 12; ++ww) {
                        int gw = g.o[ww];
                        if (st->Q[d1_x0][gw] != st->Q[d1_x0][ww] ||
                            ex0 * g.eta[ww] * st->S[d1_x0][gw] != st->S[d1_x0][ww]) {
                            ok = false;
                            break;
                        }
                    }
                    if (ok) M1.push_back(&g);
                }
                children = reduce_by(raw_ch, M1, st->placed, st->n, x1);
            }
        } else {
            xorb = (d < static_cast<int>(order.size())) ? order[d] : -1;
            if (d < static_cast<int>(order.size()) && (max_depth <= 0 || d < max_depth)) {
                children = expand_orbit(*st, order[d], mode_id, hier, node_epoch);
                if (mode_id == MODE_D1 && g_mate_sylv && d + 1 < static_cast<int>(order.size()) &&
                    order[d + 1] == (order[d] ^ 1))
                    children = sylv_filter(*st, order[d], std::move(children), mode_id, hier,
                                           node_epoch);
            }
        }

        uint64_t h = mix64(static_cast<uint64_t>(d) + 1);
        h = mix64(h ^ static_cast<uint64_t>(xorb + 2));
        for (const auto& ch : children) {
            h = mix64(h ^ 0xA5A5A5A5A5A5A5A5ULL);
            for (int i = 0; i < st->n; ++i) {
                int u = st->placed[i];
                h = mix64(h ^ static_cast<uint64_t>(ch.q[u] + 9));
                h = mix64(h ^ static_cast<uint64_t>(ch.s[u] + 9));
            }
        }
        w.hash ^= h;
        if (d == static_cast<int>(order.size())) ++w.survivors;

        for (int k = static_cast<int>(children.size()) - 1; k >= 0; --k) {
            St<M>* nxt = new St<M>(*st);
            if (mode_id >= MODE_II) {
                if (!nxt->extend_f7(order[d], children[k].s.data()))
                    die("f7 extend after accept");
            }
            nxt->apply(order[d], children[k].q.data(), children[k].s.data());
            stack.push_back({nxt, d + 1});
        }
        delete st;
    }
    return w;
}

// ---------------------------------------------------------------- Controls
template <int M>
static bool entries_ok(const int* orbits, int n, const int* Q, const int* S, bool allow_mate2) {
    using G = Geo<M>;
    uint8_t inI[G::ORB] = {};
    for (int i = 0; i < n; ++i) inI[orbits[i]] = 1;
    for (int i = 0; i < n; ++i) {
        int o = orbits[i];
        if (Q[i * n + i] || S[i * n + i]) return false;
        int n2 = 0, rsum = 0;
        for (int j = 0; j < n; ++j) {
            int q = Q[i * n + j], s = S[i * n + j];
            if (q != Q[j * n + i] || s != S[j * n + i]) return false;
            if ((q != 0 && q != 1 && q != 2) || s < -1 || s > 1) return false;
            if ((q == 1) != (s != 0)) return false;
            if (q == 2) ++n2;
            rsum += q;
        }
        if (n2 > 1 || rsum > G::PER) return false;
        int mo = o ^ 1;
        if (inI[mo]) {
            int qm = 0;
            for (int j = 0; j < n; ++j)
                if (orbits[j] == mo) qm = Q[i * n + j];
            if (allow_mate2) {
                if (qm == 2 && n2 != 1) return false;
            } else if (qm > 1) {
                return false;
            }
        }
    }
    return true;
}

template <int M>
static bool lines_ok(const int* orbits, int n, const int* Q, const int* S, bool ones_parity) {
    using G = Geo<M>;
    uint8_t inI[G::ORB] = {};
    for (int i = 0; i < n; ++i) inI[orbits[i]] = 1;
    for (int v = 0; v < M; ++v) {
        int on[64], non = 0;
        for (int k = 0; k < G::NONL[v]; ++k)
            if (inI[G::ONL[v][k]]) on[non++] = G::ONL[v][k];
        if (!non) continue;
        bool full = non == G::NONL[v];
        for (int i = 0; i < n; ++i) {
            int o = orbits[i];
            int cap = 4 - 2 * G::E[v][o];
            int es = 0, ss = 0, ones = 0;
            for (int k = 0; k < non; ++k) {
                int w = on[k];
                int j = -1;
                for (int t = 0; t < n; ++t)
                    if (orbits[t] == w) j = t;
                int q = Q[i * n + j];
                es += q;
                ss += G::GV[v][w] * S[i * n + j];
                if (q == 1) ++ones;
            }
            if (es > cap) return false;
            if (full && (es != cap || ss != 0)) return false;
            if (ones_parity && full && (ones & 1)) return false;
        }
    }
    return true;
}

template <int M>
static bool pairs_ok(const int* orbits, int n, const int* Q, const int* S) {
    using G = Geo<M>;
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b) {
            int qq = 0, ss = 0;
            for (int k = 0; k < n; ++k) {
                qq += Q[a * n + k] * Q[k * n + b];
                ss += S[a * n + k] * S[k * n + b];
            }
            int dq = 4 - G::MQ[orbits[a]][orbits[b]] - Q[a * n + b] - qq;
            int rs = -(G::GM[orbits[a]][orbits[b]] + S[a * n + b] + ss);
            int ar = std::abs(rs);
            if (dq < ar || ((dq - ar) & 1)) return false;
        }
    return true;
}

template <int M>
static int qblock(const int* orbits, int n, const int* Q, int a, int b) {
    if (a == b) return 0;
    int ia = -1, ib = -1;
    for (int i = 0; i < n; ++i) {
        if (orbits[i] == a) ia = i;
        if (orbits[i] == b) ib = i;
    }
    if (ia < 0 || ib < 0) return 0;
    return Q[ia * n + ib];
}

template <int M>
static bool a3_viol(const int* orbits, int n, const int* Q) {
    int partner[128];
    for (int i = 0; i < 128; ++i) partner[i] = -1;
    for (int i = 0; i < n; ++i) {
        int p = -1;
        for (int j = 0; j < n; ++j)
            if (Q[i * n + j] == 2) {
                p = orbits[j];
                break;
            }
        partner[orbits[i]] = p;
    }
    for (int i = 0; i < n; ++i) {
        int o = orbits[i], p = partner[o];
        if (p < 0) continue;
        for (int j = 0; j < n; ++j) {
            int w = orbits[j];
            if (qblock<M>(orbits, n, Q, w, o) == 1 && qblock<M>(orbits, n, Q, w, p) == 1) {
                int wp = partner[w];
                if (wp < 0) continue;
                if (qblock<M>(orbits, n, Q, wp, o) || qblock<M>(orbits, n, Q, wp, p)) return true;
            }
        }
    }
    return false;
}

template <int M>
static bool arc_viol(const int* orbits, int n, const int* Q) {
    using G = Geo<M>;
    uint8_t inI[G::ORB] = {};
    for (int i = 0; i < n; ++i) inI[orbits[i]] = 1;
    for (int i = 0; i < n; ++i) {
        int o = orbits[i], mo = o ^ 1;
        if (!inI[mo] || qblock<M>(orbits, n, Q, o, mo) != 1) continue;
        for (int j = 0; j < n; ++j) {
            int w = orbits[j];
            if (G::MQ[o][w] == 1 &&
                qblock<M>(orbits, n, Q, o, w) * qblock<M>(orbits, n, Q, mo, w) != 0)
                return true;
        }
    }
    return false;
}

template <int M>
static bool arc_partner_viol(const int* orbits, int n, const int* Q) {
    using G = Geo<M>;
    uint8_t inI[G::ORB] = {};
    for (int i = 0; i < n; ++i) inI[orbits[i]] = 1;
    for (int i = 0; i < n; ++i) {
        int o = orbits[i], mo = o ^ 1;
        if (!inI[mo] || qblock<M>(orbits, n, Q, o, mo) != 1) continue;
        for (int j = 0; j < n; ++j) {
            int p = orbits[j];
            if (Q[i * n + j] == 2 && G::MQ[o][p] != 0) return true;
        }
    }
    return false;
}

template <int M>
static bool star_cross_viol(const int* orbits, int n, const int* Q) {
    using G = Geo<M>;
    uint8_t inI[G::ORB] = {};
    for (int i = 0; i < n; ++i) inI[orbits[i]] = 1;
    for (int i = 0; i < n; ++i) {
        int o = orbits[i], mo = o ^ 1;
        if (!inI[mo]) continue;
        for (int j = 0; j < n; ++j) {
            int p = orbits[j];
            if (Q[i * n + j] == 2 && G::MQ[o][p] == 1) {
                if (qblock<M>(orbits, n, Q, p, mo) != 0) return true;
            }
        }
    }
    return false;
}

template <int M>
static bool hier_noc4_viol(const int* orbits, int n, const int* Q) {
    using G = Geo<M>;
    uint8_t inI[G::ORB] = {};
    for (int i = 0; i < n; ++i) inI[orbits[i]] = 1;
    for (int v = 1; v < M; ++v) {
        int line[32], nl = 0;
        for (int k = 0; k < G::NONL[v]; ++k) {
            int o = G::ONL[v][k];
            if (inI[o]) line[nl++] = o;
        }
        for (int a = 0; a < nl; ++a)
            for (int b = a + 1; b < nl; ++b) {
                int common = 0;
                for (int c = 0; c < nl; ++c) {
                    if (c == a || c == b) continue;
                    if (qblock<M>(orbits, n, Q, line[a], line[c]) == 1 &&
                        qblock<M>(orbits, n, Q, line[b], line[c]) == 1)
                        ++common;
                }
                if (common >= 2) return true;
            }
    }
    return false;
}

template <int M>
static bool b1_viol(const int* orbits, int n, const int* Q) {
    using G = Geo<M>;
    uint8_t inI[G::ORB] = {};
    for (int i = 0; i < n; ++i) inI[orbits[i]] = 1;
    int partner[128];
    for (int i = 0; i < 128; ++i) partner[i] = -2;
    for (int i = 0; i < n; ++i) {
        int p = -1;
        for (int j = 0; j < n; ++j)
            if (Q[i * n + j] == 2) {
                p = orbits[j];
                break;
            }
        partner[orbits[i]] = p;
    }
    for (int v = 0; v < M; ++v) {
        bool full = true;
        for (int k = 0; k < G::NONL[v]; ++k)
            if (!inI[G::ONL[v][k]]) full = false;
        if (!full) continue;
        int off = 0;
        for (int k = 0; k < G::NONL[v]; ++k) {
            int o = G::ONL[v][k];
            int p = partner[o];
            bool in_line = p >= 0 && G::E[v][p];
            if (p < 0 || !in_line) ++off;
        }
        if (off == 2) return true;
    }
    return false;
}

template <int M>
static bool odd_viol(const int* orbits, int n, const int* Q) {
    using G = Geo<M>;
    uint8_t inI[G::ORB] = {};
    for (int i = 0; i < n; ++i) inI[orbits[i]] = 1;
    for (int v = 0; v < M; ++v) {
        bool full = true;
        for (int k = 0; k < G::NONL[v]; ++k)
            if (!inI[G::ONL[v][k]]) full = false;
        if (!full) continue;
        int nl = G::NONL[v];
        int nbr[32][32], nn[32] = {};
        for (int i = 0; i < nl; ++i)
            for (int j = 0; j < nl; ++j)
                if (i != j && qblock<M>(orbits, n, Q, G::ONL[v][i], G::ONL[v][j]) == 1)
                    nbr[i][nn[i]++] = j;
        bool seen[32] = {};
        for (int i = 0; i < nl; ++i) {
            if (seen[i] || nn[i] != 2) continue;
            seen[i] = true;
            int cyc = 1, prev = i, cur = nbr[i][0], guard = 0;
            bool good = true;
            while (cur != i) {
                if (seen[cur] || nn[cur] != 2) {
                    good = false;
                    break;
                }
                seen[cur] = true;
                ++cyc;
                int a = nbr[cur][0], b = nbr[cur][1];
                int nxt = a != prev ? a : b;
                prev = cur;
                cur = nxt;
                if (++guard > nl) {
                    good = false;
                    break;
                }
            }
            if (good && (cyc & 1)) return true;
        }
    }
    return false;
}

template <int M>
static bool bu3_viol(const int* orbits, int n, const int* Q) {
    if (M != 7) return false;
    uint8_t inI[64] = {};
    for (int i = 0; i < n; ++i) inI[orbits[i]] = 1;
    auto base_index = [](int a, int b) {
        int idx = 0;
        for (int i = 0; i < a; ++i) idx += (M - 1 - i);
        return idx + (b - a - 1);
    };
    for (int v = 0; v < M; ++v) {
        int bases[8], nb = 0;
        for (int j = 0; j < M; ++j) {
            if (j == v) continue;
            int a = v < j ? v : j, b = v < j ? j : v;
            bases[nb++] = base_index(a, b);
        }
        for (int i = 0; i < nb; ++i)
            for (int j = i + 1; j < nb; ++j)
                for (int k = j + 1; k < nb; ++k) {
                    int tri[3] = {bases[i], bases[j], bases[k]};
                    int orbs[6];
                    bool all = true;
                    for (int t = 0; t < 3; ++t) {
                        orbs[2 * t] = 2 * tri[t];
                        orbs[2 * t + 1] = orbs[2 * t] + 1;
                        if (!inI[orbs[2 * t]] || !inI[orbs[2 * t + 1]]) all = false;
                    }
                    if (!all) continue;
                    uint8_t inside[64] = {};
                    for (int t = 0; t < 6; ++t) inside[orbs[t]] = 1;
                    bool closed = true;
                    for (int t = 0; t < 6 && closed; ++t)
                        for (int w = 0; w < n; ++w) {
                            int ow = orbits[w];
                            if (inside[ow]) continue;
                            if (qblock<M>(orbits, n, Q, orbs[t], ow) > 0) {
                                closed = false;
                                break;
                            }
                        }
                    if (closed) return true;
                }
    }
    return false;
}

template <int M>
static bool idempotent_block(const int* orbits, int n, const int* Q, const int* S) {
    using G = Geo<M>;
    if (n != G::ORB) return false;
    for (int p = 0; p < 4; ++p) {
        std::vector<int64_t> Mtx(static_cast<size_t>(n) * n), MM(static_cast<size_t>(n) * n);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                int X = G::KIND[p] ? Q[i * n + j] : S[i * n + j];
                Mtx[i * n + j] = static_cast<int64_t>(G::C[p][orbits[i]][orbits[j]]) +
                                 static_cast<int64_t>(G::COEFF[p]) * X;
            }
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                int64_t s = 0;
                for (int k = 0; k < n; ++k) s += Mtx[i * n + k] * Mtx[k * n + j];
                MM[i * n + j] = s;
            }
        int64_t lam = G::LAM[p];
        int64_t tr = 0;
        for (int i = 0; i < n; ++i) {
            tr += Mtx[i * n + i];
            for (int j = 0; j < n; ++j)
                if (MM[i * n + j] != lam * Mtx[i * n + j]) return false;
        }
        if (lam == 0 || tr % lam) return false;
        if (tr / lam != G::RMAX[p]) return false;
    }
    return true;
}

template <int M>
static bool strong_cd08(const int* orbits, int n, const int* Q, const int* S) {
    using G = Geo<M>;
    if (n > kCap) return false;
    for (int p = 0; p < 4; ++p) {
        std::vector<int> A(static_cast<size_t>(n) * n), U(static_cast<size_t>(n) * n);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                int X = G::KIND[p] ? Q[i * n + j] : S[i * n + j];
                int m = G::C[p][orbits[i]][orbits[j]] + G::COEFF[p] * X;
                A[i * n + j] = m;
                U[i * n + j] = (i == j ? G::LAM[p] : 0) - m;
            }
        int rk = 0;
        if (!psd_rank(A.data(), n, n, rk) || rk > G::RMAX[p]) return false;
        int rk2 = 0;
        if (!psd_rank(U.data(), n, n, rk2)) return false;
    }
    return true;
}

template <int M>
static bool r13_block(const int* orbits, int n, const int* S) {
    using G = Geo<M>;
    if (n > kCap) die("r13 n");
    std::vector<int> A(static_cast<size_t>(n) * n);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            A[i * n + j] = G::C[0][orbits[i]][orbits[j]] + G::COEFF[0] * S[i * n + j];
    return r13_raw(A.data(), n);
}

template <int M>
static bool frame_accept(int mode_id, bool allow, const int* orbits, int n, const int* Q,
                         const int* S) {
    using G = Geo<M>;
    if (!entries_ok<M>(orbits, n, Q, S, allow)) return false;
    if (!lines_ok<M>(orbits, n, Q, S, true)) return false;
    if (!pairs_ok<M>(orbits, n, Q, S)) return false;
    if (a3_viol<M>(orbits, n, Q) || arc_viol<M>(orbits, n, Q) || b1_viol<M>(orbits, n, Q) ||
        odd_viol<M>(orbits, n, Q) || bu3_viol<M>(orbits, n, Q))
        return false;
    if (mode_id >= MODE_III && M == 7) {
        if (arc_partner_viol<M>(orbits, n, Q) || star_cross_viol<M>(orbits, n, Q)) return false;
    }
    bool alg = (n == G::ORB) ? idempotent_block<M>(orbits, n, Q, S)
                             : strong_cd08<M>(orbits, n, Q, S);
    if (!alg) return false;
    if (mode_id >= MODE_II && !r13_block<M>(orbits, n, S)) return false;
    if (mode_id >= MODE_III && M == 7) {
        std::vector<int> B(static_cast<size_t>(n) * n);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                B[i * n + j] = G::C[0][orbits[i]][orbits[j]] + G::COEFF[0] * S[i * n + j];
        if (!raw_mod49_343(B.data(), n, true)) return false;
    }
    return true;
}

// v3 exact cuts on a whole control frame (positive controls for the new rules). For each
// projector: exact GMP Bareiss with largest-diagonal pivoting gives the rank r and the last
// pivot minor D_r. Corank0_Sq when r = r_max; for m = 7 and M_sS also MsSExactSquare at
// r = 15 and W15 at r in {14, 15}. Returns the number of rules applied in *applied.
static uint64_t g_v3f_total = 0, g_v3f_pass = 0, g_v3f_with_rule = 0;
static uint64_t g_v3f_corank0 = 0, g_v3f_msS = 0, g_v3f_w15 = 0;
template <int M>
V3_EXACT static bool frame_v3_ok(const int* orbits, int n, const int* Q, const int* S, int* applied) {
    using G = Geo<M>;
    *applied = 0;
    for (int p = 0; p < 4; ++p) {
        std::vector<int> A(static_cast<size_t>(n) * n);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                int X = G::KIND[p] ? Q[i * n + j] : S[i * n + j];
                A[i * n + j] = G::C[p][orbits[i]][orbits[j]] + G::COEFF[p] * X;
            }
        std::vector<__mpz_struct> Z(static_cast<size_t>(n) * n);
        for (int i = 0; i < n * n; ++i) mpz_init_set_si(&Z[i], A[i]);
        mpz_t pv, num, tmp, last;
        mpz_init_set_si(pv, 1);
        mpz_init(num);
        mpz_init(tmp);
        mpz_init_set_si(last, 1);
        int r = 0;
        bool psd = true;
        for (int k = 0; k < n; ++k) {
            int b = k;
            for (int i = k + 1; i < n; ++i)
                if (mpz_cmp(&Z[i * n + i], &Z[b * n + b]) > 0) b = i;
            if (b != k) {
                for (int j = 0; j < n; ++j) mpz_swap(&Z[k * n + j], &Z[b * n + j]);
                for (int i = 0; i < n; ++i) mpz_swap(&Z[i * n + k], &Z[i * n + b]);
            }
            int sg = mpz_sgn(&Z[k * n + k]);
            if (sg < 0) psd = false;
            if (sg <= 0) break;
            ++r;
            mpz_set(last, &Z[k * n + k]);
            for (int i = k + 1; i < n; ++i)
                for (int j = k + 1; j < n; ++j) {
                    mpz_mul(num, &Z[k * n + k], &Z[i * n + j]);
                    mpz_mul(tmp, &Z[i * n + k], &Z[k * n + j]);
                    mpz_sub(num, num, tmp);
                    mpz_tdiv_qr(&Z[i * n + j], tmp, num, pv);
                    if (mpz_sgn(tmp) != 0) die("frame_v3: Bareiss remainder");
                }
            mpz_set(pv, &Z[k * n + k]);
        }
        bool ok = psd;
        if (ok && r == G::RMAX[p] && g_corank0) {
            ++*applied;
            ++g_v3f_corank0;
            if (!corank0_sq_ok(last, G::LAM[p], false)) ok = false;
            if (ok && M == 7 && p == 0) {
                ++g_v3f_msS;
                if (!corank0_sq_ok(last, G::LAM[p], true)) ok = false;
            }
        }
        if (ok && M == 7 && p == 0 && (r == 14 || r == 15) && n <= kFN) {
            ++*applied;
            ++g_v3f_w15;
            int rk = 0;
            bool unf = false;
            int sv = g_hasse;
            g_hasse = 2;
            if (!w15_matrix_verdict(A.data(), n, &rk, &unf)) ok = false;
            g_hasse = sv;
        }
        for (auto& z : Z) mpz_clear(&z);
        mpz_clear(pv);
        mpz_clear(num);
        mpz_clear(tmp);
        mpz_clear(last);
        if (!ok) return false;
    }
    return true;
}

template <int M>
static bool parity_viol(const int* orbits, int n, const int* Q) {
    using G = Geo<M>;
    uint8_t inI[G::ORB] = {};
    for (int i = 0; i < n; ++i) inI[orbits[i]] = 1;
    for (int v = 0; v < M; ++v) {
        int on[64], non = 0;
        for (int k = 0; k < G::NONL[v]; ++k)
            if (inI[G::ONL[v][k]]) on[non++] = G::ONL[v][k];
        if (non != G::NONL[v]) continue;
        for (int i = 0; i < n; ++i) {
            int ones = 0;
            for (int k = 0; k < non; ++k) {
                int w = on[k];
                int j = -1;
                for (int t = 0; t < n; ++t)
                    if (orbits[t] == w) j = t;
                if (j >= 0 && Q[i * n + j] == 1) ++ones;
            }
            if (ones & 1) return true;
        }
    }
    return false;
}

static bool rule_fire(const std::string& rule, int m, const std::vector<int>& orbits,
                      const std::vector<int>& Q) {
    auto run = [&](auto dummy) {
        constexpr int M = decltype(dummy)::value;
        const int* o = orbits.data();
        const int* q = Q.data();
        int n = static_cast<int>(orbits.size());
        if (rule == "parity") return parity_viol<M>(o, n, q);
        if (rule == "odd") return odd_viol<M>(o, n, q);
        if (rule == "b1") return b1_viol<M>(o, n, q);
        if (rule == "bu3") return bu3_viol<M>(o, n, q);
        if (rule == "a3") return a3_viol<M>(o, n, q);
        if (rule == "arc") return arc_viol<M>(o, n, q);
        if (rule == "arc_partner") return arc_partner_viol<M>(o, n, q);
        if (rule == "star_cross") return star_cross_viol<M>(o, n, q);
        if (rule == "hier_noc4") return hier_noc4_viol<M>(o, n, q);
        die("unknown rule " + rule);
        return false;
    };
    if (m == 7) return run(std::integral_constant<int, 7>{});
    if (m == 2) return run(std::integral_constant<int, 2>{});
    if (m == 11) return run(std::integral_constant<int, 11>{});
    die("rule m");
    return false;
}

static int parse_mode(const std::string& m) {
    if (m == "I") return MODE_I;
    if (m == "II") return MODE_II;
    if (m == "III") return MODE_III;
    if (m == "D1") return MODE_D1;
    die("unknown mode " + m);
    return MODE_I;
}

static int run_controls(const std::string& path) {
    std::ifstream in(path);
    if (!in) die("cannot open " + path);
    std::vector<std::string> lines;
    std::string s;
    while (std::getline(in, s)) {
        if (!s.empty() && s.back() == '\r') s.pop_back();
        lines.push_back(std::move(s));
    }
    size_t i = 0;
    auto next = [&]() -> std::string {
        while (i < lines.size() && (lines[i].empty() || lines[i][0] == '#')) ++i;
        if (i >= lines.size()) return {};
        return lines[i++];
    };
    std::string head = next();
    if (head.rfind("CONTROLS", 0) != 0) die("controls header");
    int ncase = 0, npass = 0;
    while (true) {
        std::string h = next();
        if (h.empty() || h == "END") break;
        std::stringstream hs(h);
        std::string tag, name, kind;
        int expect = -1;
        hs >> tag >> name >> kind >> expect;
        if (tag != "CASE" || expect < 0) die("bad case " + h);
        bool got = false;
        if (kind == "FRAME") {
            std::stringstream ms(next());
            int m, allow;
            std::string mode;
            ms >> m >> mode >> allow;
            int n = std::stoi(next());
            std::vector<int> orbits, Q(n * n), S(n * n);
            {
                std::stringstream ss(next());
                int v;
                while (ss >> v) orbits.push_back(v);
            }
            for (int a = 0; a < n; ++a) {
                std::stringstream ss(next());
                for (int b = 0; b < n; ++b) ss >> Q[a * n + b];
            }
            for (int a = 0; a < n; ++a) {
                std::stringstream ss(next());
                for (int b = 0; b < n; ++b) ss >> S[a * n + b];
            }
            int mode_id = parse_mode(mode);
            if (m == 2)
                got = frame_accept<2>(mode_id, allow != 0, orbits.data(), n, Q.data(), S.data());
            else if (m == 7)
                got = frame_accept<7>(mode_id, allow != 0, orbits.data(), n, Q.data(), S.data());
            else if (m == 11)
                got = frame_accept<11>(mode_id, allow != 0, orbits.data(), n, Q.data(), S.data());
            else
                die("frame m");
            if (expect != 0) {
                int applied = 0;
                bool v3 = (m == 2)    ? frame_v3_ok<2>(orbits.data(), n, Q.data(), S.data(), &applied)
                          : (m == 7) ? frame_v3_ok<7>(orbits.data(), n, Q.data(), S.data(), &applied)
                                     : frame_v3_ok<11>(orbits.data(), n, Q.data(), S.data(), &applied);
                ++g_v3f_total;
                if (v3) ++g_v3f_pass;
                if (applied) ++g_v3f_with_rule;
                std::printf("V3FRAME %s m %d n %d rules_applied %d %s\n", name.c_str(), m, n,
                            applied, v3 ? "PASS" : "FAIL");
            }
        } else if (kind == "RAWPSD" || kind == "RAWR13" || kind == "RAWMOD49" ||
                   kind == "RAWMOD343") {
            int rmax = 0;
            if (kind == "RAWPSD") rmax = std::stoi(next());
            int n = std::stoi(next());
            std::vector<int> A(n * n);
            for (int a = 0; a < n; ++a) {
                std::stringstream ss(next());
                for (int b = 0; b < n; ++b) ss >> A[a * n + b];
            }
            if (kind == "RAWR13") {
                got = r13_raw(A.data(), n);
            } else if (kind == "RAWMOD49") {
                got = raw_mod49_343(A.data(), n, false);
            } else if (kind == "RAWMOD343") {
                got = raw_mod49_343(A.data(), n, true);
            } else {
                got = psd_weak(A.data(), n, n, rmax);
                if (name == "cd08_schur0_exact" && n == 2) {
                    Fact f;
                    int lead[1] = {A[0]};
                    if (parent_factor(lead, 1, 1, f) != 1) die("schur0 factor");
                    int c[1] = {A[1]};
                    int why = 0;
                    int iv = decide_iv(f, c, A[3], rmax, why);
                    if (iv != -1) die("schur 0 was decided by the interval");
                    ++g_fb_bareiss;
                }
            }
        } else if (kind == "RULE") {
            std::stringstream rs(next());
            std::string rule;
            int m = 0;
            rs >> rule >> m;
            int n = std::stoi(next());
            std::vector<int> orbits, Q(n * n);
            {
                std::stringstream ss(next());
                int v;
                while (ss >> v) orbits.push_back(v);
            }
            for (int a = 0; a < n; ++a) {
                std::stringstream ss(next());
                for (int b = 0; b < n; ++b) ss >> Q[a * n + b];
            }
            bool viol = rule_fire(rule, m, orbits, Q);
            got = !viol;
        } else {
            die("kind " + kind);
        }
        bool ok = got == (expect != 0);
        std::printf("CASE %s %s\n", name.c_str(), ok ? "PASS" : "FAIL");
        if (!ok)
            std::fprintf(stderr, "engine1 control %s expect %d got %d\n", name.c_str(), expect,
                         got ? 1 : 0);
        ++ncase;
        npass += ok;
    }
    std::printf("CONTROLS_%s %d %d\n", npass == ncase ? "PASS" : "FAIL", npass, ncase);
    std::printf("POSITIVE_FRAMES_V3_PASS %llu %llu with_rule %llu corank0_checks %llu "
                "msS_checks %llu w15_checks %llu\n",
                (unsigned long long)g_v3f_pass, (unsigned long long)g_v3f_total,
                (unsigned long long)g_v3f_with_rule, (unsigned long long)g_v3f_corank0,
                (unsigned long long)g_v3f_msS, (unsigned long long)g_v3f_w15);
    if (g_v3f_pass != g_v3f_total) return 1;
    return npass == ncase ? 0 : 1;
}

static void run_search(const std::string& path, int mode_id, const std::string& order_name,
                       int max_depth, uint64_t node_cap, int max_roots) {
    Geo<7>::init();
    auto roots = load_roots(path);
    std::vector<int> fixed;
    if (order_name == "r0r1") fixed = note73<7>();
    else if (order_name == "tri") fixed = static_tri_order();
    require_round(FE_UPWARD, "search");
    auto t0 = std::chrono::steady_clock::now();
    uint64_t nodes = 0, surv = 0;
    int nrun = static_cast<int>(roots.size());
    if (max_roots > 0 && max_roots < nrun) nrun = max_roots;
    for (int id = 0; id < nrun; ++id) {
        const Root& rt = roots[id];
        std::vector<int> ord;
        if (order_name == "r0r1" || order_name == "tri") ord = fixed;
        else ord = rt.order;
        Walk w = search_root<7>(rt, mode_id, order_name, ord, max_depth, node_cap);
        nodes += w.nodes;
        surv += w.survivors;
        std::printf("R %d %llu %d %llu %llu", id, (unsigned long long)w.nodes, w.maxd,
                    (unsigned long long)w.survivors, (unsigned long long)w.hash);
        for (int d = 0; d < 8; ++d) std::printf(" %llu", (unsigned long long)w.hist[d]);
        std::printf("\n");
        std::fflush(stdout);
    }
    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    std::printf("TOTAL %d %llu %llu\n", nrun, (unsigned long long)nodes, (unsigned long long)surv);
    std::printf("TIME_S %.6f\n", sec);
    std::printf(
        "COUNTERS laws %llu f7 %llu killed_leg49 %llu killed_val7 %llu "
        "killed_iv_free %llu killed_iv_schur %llu killed_iv_rank %llu "
        "accepted_iv_fast %llu fallback_bareiss %llu fb_bigint %llu "
        "max_bits %d raw %llu uncertified_float_rejects 0\n",
        (unsigned long long)g_killed_laws, (unsigned long long)g_killed_f7,
        (unsigned long long)g_killed_leg49, (unsigned long long)g_killed_val7,
        (unsigned long long)g_killed_iv_free, (unsigned long long)g_killed_iv_schur,
        (unsigned long long)g_killed_iv_rank, (unsigned long long)g_accepted_iv_fast,
        (unsigned long long)g_fb_bareiss, (unsigned long long)g_fallback_bigint, g_max_bits,
        (unsigned long long)g_raw_cands);
    std::printf(
        "V3COUNTERS msS_exact %d hasse %d mate_sylv %d corank0 %d killed_corank0_sq %llu "
        "killed_msS_exact_sq %llu killed_w15_det %llu killed_w15_p2 %llu killed_w15_p7 %llu killed_w15_odd %llu "
        "w15_checks %llu killed_mate_sylv %llu sylv_pairs %llu xpiv_builds %llu xpiv_mpz %llu "
        "mpz_border %llu factor_calls %llu unfactored %llu\n",
        g_msS_exact, g_hasse, g_mate_sylv, g_corank0, (unsigned long long)g_k_corank0,
        (unsigned long long)g_k_msS, (unsigned long long)g_k_w15_det, (unsigned long long)g_k_w15_p2,
        (unsigned long long)g_k_w15_p7, (unsigned long long)g_k_w15_odd,
        (unsigned long long)g_w15_checks, (unsigned long long)g_k_sylv,
        (unsigned long long)g_sylv_pairs, (unsigned long long)g_xpiv_builds,
        (unsigned long long)g_xpiv_mpz, (unsigned long long)g_mpz_border,
        (unsigned long long)g_factor_calls, (unsigned long long)g_unfactored);
    double nps = sec > 0 ? static_cast<double>(nodes) / sec : 0;
    std::printf("RATE nodes_per_s %.3f raw_per_s %.3f enum_s %.3f filt_s %.3f rec %llu\n", nps,
                sec > 0 ? g_raw_cands / sec : 0, g_us_enum / 1e6, g_us_filt / 1e6,
                (unsigned long long)g_rec_calls);
    require_round(FE_TONEAREST, "restore");
}

// ---- GMP W15 verdict (Gate 0 harness; any size). Leading minors in mpz, factorization by trial
// division, deterministic Miller-Rabin below 3.3e24 (first 13 prime bases, Sorenson-Webster),
// Pollard rho in mpz. A cofactor >= 3.3e24 that GMP only calls a probable prime is recorded as
// uncertified (*unf = true); the harness reports how many cases have one.
static bool mr_det_mpz(const mpz_t n) {
    static const unsigned long bases[13] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41};
    if (mpz_cmp_ui(n, 2) < 0) return false;
    for (unsigned long b : bases) {
        if (mpz_cmp_ui(n, b) == 0) return true;
        if (mpz_divisible_ui_p(n, b)) return false;
    }
    mpz_t d, x, nm1;
    mpz_init(d);
    mpz_init(x);
    mpz_init(nm1);
    mpz_sub_ui(nm1, n, 1);
    mpz_set(d, nm1);
    unsigned long s = mpz_scan1(d, 0);
    mpz_tdiv_q_2exp(d, d, s);
    bool prime = true;
    for (unsigned long b : bases) {
        mpz_set_ui(x, b);
        mpz_powm(x, x, d, n);
        if (mpz_cmp_ui(x, 1) == 0 || mpz_cmp(x, nm1) == 0) continue;
        bool comp = true;
        for (unsigned long i = 1; i < s; ++i) {
            mpz_mul(x, x, x);
            mpz_mod(x, x, n);
            if (mpz_cmp(x, nm1) == 0) {
                comp = false;
                break;
            }
        }
        if (comp) {
            prime = false;
            break;
        }
    }
    mpz_clear(d);
    mpz_clear(x);
    mpz_clear(nm1);
    return prime;
}

// odd prime factors (with exponent parity) of |n| != 0, appended to out as decimal strings
V3_EXACT static void factor_mpz(const mpz_t n0, std::vector<std::pair<std::string, int>>& out,
                                bool* unf) {
    mpz_t n, f;
    mpz_init(n);
    mpz_init(f);
    mpz_abs(n, n0);
    for (unsigned long p = 2; p < 100000 && mpz_cmp_ui(n, 1) > 0; ++p) {
        if (p > 2 && !(p & 1)) continue;
        if (!mpz_divisible_ui_p(n, p)) continue;
        bool pr = true;
        for (unsigned long d = 2; d * d <= p; ++d)
            if (p % d == 0) {
                pr = false;
                break;
            }
        if (!pr) continue;
        int e = 0;
        while (mpz_divisible_ui_p(n, p)) {
            mpz_divexact_ui(n, n, p);
            ++e;
        }
        out.push_back({std::to_string(p), e});
    }
    std::vector<std::string> stack;
    std::vector<std::string> primes;
    if (mpz_cmp_ui(n, 1) > 0) stack.push_back(mpz_get_str(nullptr, 10, n));
    mpz_t m, x, y, c, g, t, lim;
    mpz_init(m);
    mpz_init(x);
    mpz_init(y);
    mpz_init(c);
    mpz_init(g);
    mpz_init(t);
    mpz_init_set_str(lim, "3317044064679887385961981", 10);
    while (!stack.empty()) {
        mpz_set_str(m, stack.back().c_str(), 10);
        stack.pop_back();
        if (mpz_cmp_ui(m, 1) == 0) continue;
        if (mpz_cmp(m, lim) < 0) {
            if (mr_det_mpz(m)) {
                primes.push_back(mpz_get_str(nullptr, 10, m));
                continue;
            }
        } else if (mpz_probab_prime_p(m, 40)) {
            *unf = true;  // probable prime, not certified
            primes.push_back(mpz_get_str(nullptr, 10, m));
            continue;
        }
        if (mpz_perfect_square_p(m)) {
            mpz_sqrt(t, m);
            std::string q = mpz_get_str(nullptr, 10, t);
            stack.push_back(q);
            stack.push_back(q);
            continue;
        }
        bool split = false;
        for (unsigned long cc = 1; cc < 64 && !split; ++cc) {
            mpz_set_ui(x, 2);
            mpz_set_ui(y, 2);
            mpz_set_ui(c, cc);
            mpz_set_ui(g, 1);
            for (unsigned long it = 0; it < 50000000UL && mpz_cmp_ui(g, 1) == 0; ++it) {
                mpz_mul(x, x, x);
                mpz_add(x, x, c);
                mpz_mod(x, x, m);
                mpz_mul(y, y, y);
                mpz_add(y, y, c);
                mpz_mod(y, y, m);
                mpz_mul(y, y, y);
                mpz_add(y, y, c);
                mpz_mod(y, y, m);
                mpz_sub(t, x, y);
                mpz_gcd(g, t, m);
            }
            if (mpz_cmp_ui(g, 1) != 0 && mpz_cmp(g, m) != 0) {
                split = true;
                stack.push_back(mpz_get_str(nullptr, 10, g));
                mpz_divexact(t, m, g);
                stack.push_back(mpz_get_str(nullptr, 10, t));
            }
        }
        if (!split) {
            *unf = true;
            primes.push_back(mpz_get_str(nullptr, 10, m));
        }
    }
    std::sort(primes.begin(), primes.end());
    for (size_t i = 0; i < primes.size();) {
        size_t j = i;
        while (j < primes.size() && primes[j] == primes[i]) ++j;
        out.push_back({primes[i], static_cast<int>(j - i)});
        i = j;
    }
    for (mpz_ptr z : {n, f, m, x, y, c, g, t, lim}) mpz_clear(z);
}

// Hilbert symbol (a, b)_p for nonzero mpz a, b and a prime p (mpz).
V3_EXACT static int hilb_mpz(const mpz_t a0, const mpz_t b0, const mpz_t p) {
    mpz_t a, b;
    mpz_init_set(a, a0);
    mpz_init_set(b, b0);
    long al = static_cast<long>(mpz_remove(a, a, p));
    long be = static_cast<long>(mpz_remove(b, b, p));
    int r;
    if (mpz_cmp_ui(p, 2) == 0) {
        long u8 = static_cast<long>(mpz_fdiv_ui(a, 8)), v8 = static_cast<long>(mpz_fdiv_ui(b, 8));
        int eu = (u8 & 3) == 3, ev = (v8 & 3) == 3;
        int wu = (u8 == 3 || u8 == 5), wv = (v8 == 3 || v8 == 5);
        int ex = (eu & ev) ^ ((al & 1) & wv) ^ ((be & 1) & wu);
        r = ex ? -1 : 1;
    } else {
        int eps = mpz_fdiv_ui(p, 4) == 3 ? 1 : 0;
        r = ((al & be & eps) & 1) ? -1 : 1;
        if (be & 1) r *= mpz_jacobi(a, p);
        if (al & 1) r *= mpz_jacobi(b, p);
    }
    mpz_clear(a);
    mpz_clear(b);
    return r;
}

// W15 verdict on a PSD integer matrix with GMP leading minors. Returns 1 accept, 0 reject.
V3_EXACT static int w15_matrix_verdict_mpz(const int* A, int n, int* rank_out, bool* unf) {
    *unf = false;
    std::vector<__mpz_struct> Z(static_cast<size_t>(n) * n);
    for (int i = 0; i < n * n; ++i) mpz_init_set_si(&Z[i], A[i]);
    std::vector<__mpz_struct> D(static_cast<size_t>(n) + 1);
    for (auto& z : D) mpz_init(&z);
    mpz_set_ui(&D[0], 1);
    mpz_t pv, num, tmp;
    mpz_init_set_si(pv, 1);
    mpz_init(num);
    mpz_init(tmp);
    int r = 0;
    bool psd = true;
    for (int k = 0; k < n; ++k) {
        int b = k;
        for (int i = k + 1; i < n; ++i)
            if (mpz_cmp(&Z[i * n + i], &Z[b * n + b]) > 0) b = i;
        if (b != k) {
            for (int j = 0; j < n; ++j) mpz_swap(&Z[k * n + j], &Z[b * n + j]);
            for (int i = 0; i < n; ++i) mpz_swap(&Z[i * n + k], &Z[i * n + b]);
        }
        int sg = mpz_sgn(&Z[k * n + k]);
        if (sg < 0) psd = false;
        if (sg <= 0) {
            for (int i = k; i < n && psd; ++i)
                for (int j = k; j < n; ++j)
                    if (mpz_sgn(&Z[i * n + j]) != 0) psd = false;
            break;
        }
        ++r;
        mpz_set(&D[r], &Z[k * n + k]);
        for (int i = k + 1; i < n; ++i)
            for (int j = k + 1; j < n; ++j) {
                mpz_mul(num, &Z[k * n + k], &Z[i * n + j]);
                mpz_mul(tmp, &Z[i * n + k], &Z[k * n + j]);
                mpz_sub(num, num, tmp);
                mpz_tdiv_qr(&Z[i * n + j], tmp, num, pv);
                if (mpz_sgn(tmp) != 0) die("w15 mpz: Bareiss remainder");
            }
        mpz_set(pv, &Z[k * n + k]);
    }
    *rank_out = r;
    int verdict = 1;
    if (!psd) verdict = 0;
    else if (r == 14 || r == 15) {
        if (r == 15 && !mpz_perfect_square_p(&D[15])) verdict = 0;
        std::vector<std::string> ps = {"2", "7"};
        for (int k = 1; k <= r && verdict; ++k) {
            std::vector<std::pair<std::string, int>> f;
            factor_mpz(&D[k], f, unf);
            for (auto& [q, e] : f)
                if (q != "2" && (e & 1) && std::find(ps.begin(), ps.end(), q) == ps.end())
                    ps.push_back(q);
        }
        mpz_t p, nb, m1;
        mpz_init(p);
        mpz_init(nb);
        mpz_init_set_si(m1, -1);
        for (size_t i = 0; i < ps.size() && verdict; ++i) {
            mpz_set_str(p, ps[i].c_str(), 10);
            int v = 1;
            for (int k = 1; k < r; ++k) {
                mpz_neg(nb, &D[k + 1]);
                v *= hilb_mpz(&D[k], nb, p);
            }
            if (r == 14) v *= hilb_mpz(&D[14], m1, p);
            int target = (ps[i] == "2" || ps[i] == "7") ? -1 : 1;
            if (v != target) verdict = 0;
        }
        mpz_clear(p);
        mpz_clear(nb);
        mpz_clear(m1);
    }
    for (auto& z : Z) mpz_clear(&z);
    for (auto& z : D) mpz_clear(&z);
    mpz_clear(pv);
    mpz_clear(num);
    mpz_clear(tmp);
    return verdict;
}

// ---------------------------------------------------------------- Gate 0 harness (W15)
// Input lines: "C <name> <n> <n*n entries> E <qf verdict>". Prints one line per case:
// "G <name> <n> <rank> <v3 verdict> <qf verdict> <unfactored>" and a summary.
V3_EXACT static int run_gate0(const std::string& path) {
    std::ifstream in(path);
    if (!in) die("cannot open gate0 file");
    int saved = g_hasse;
    g_hasse = 2;
    std::string tag, name, etag;
    uint64_t tot = 0, mism[17] = {}, cnt[17] = {}, unf = 0, mism_rej = 0, mism_acc = 0, xchk = 0, xdiff = 0;
    while (in >> tag) {
        if (tag != "C") die("gate0: bad tag");
        int n;
        in >> name >> n;
        if (n < 1 || n > kFN) die("gate0: bad n");
        std::vector<int> A(static_cast<size_t>(n) * n);
        for (auto& v : A) in >> v;
        int ev;
        in >> etag >> ev;
        if (etag != "E") die("gate0: missing E");
        int rank = 0;
        bool u = false;
        int v = w15_matrix_verdict_mpz(A.data(), n, &rank, &u);
        if (u) ++unf;
        // cross-check against the int64 search path wherever its minors fit (m = 7 sizes)
        {
            XPiv xp;
            xpiv_build(A.data(), n, n, xp);
            bool fits = !xp.big && xp.psd;
            for (int k = 1; k <= xp.r && fits; ++k)
                if (xp.D[k] <= 0 || xp.D[k] > (static_cast<i128>(1) << 62)) fits = false;
            if (fits) {
                int rk2 = 0;
                bool u2 = false;
                int v2 = w15_matrix_verdict(A.data(), n, &rk2, &u2);
                ++xchk;
                if (v2 != v || rk2 != rank) ++xdiff;
            }
        }
        ++tot;
        ++cnt[rank];
        if (v != ev) {
            ++mism[rank];
            if (v == 0) ++mism_rej;
            else ++mism_acc;
        }
        std::printf("G %s %d %d %d %d %d\n", name.c_str(), n, rank, v, ev, u ? 1 : 0);
    }
    g_hasse = saved;
    std::printf("GATE0_TOTAL %llu UNFACTORED %llu\n", (unsigned long long)tot, (unsigned long long)unf);
    for (int r = 0; r <= 16; ++r)
        if (cnt[r])
            std::printf("GATE0_RANK %d cases %llu mismatches %llu\n", r, (unsigned long long)cnt[r],
                        (unsigned long long)mism[r]);
    std::printf("GATE0_INT64_PATH_CROSSCHECK cases %llu disagreements %llu\n",
                (unsigned long long)xchk, (unsigned long long)xdiff);
    std::printf("GATE0_MISMATCH v3_reject_qf_accept %llu v3_accept_qf_reject %llu\n",
                (unsigned long long)mism_rej, (unsigned long long)mism_acc);
    return 0;
}

int main(int argc, char** argv) {
    std::string mode = "II", order = "k3", controls, file;
    int max_depth = 0, max_roots = 0;
    uint64_t node_cap = 0;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto need = [&](const char* name) {
            if (i + 1 >= argc) die(std::string("missing value for ") + name);
            return std::string(argv[++i]);
        };
        if (a == "--mode") mode = need("--mode");
        else if (a == "--order") order = need("--order");
        else if (a == "--max-depth") max_depth = std::stoi(need("--max-depth"));
        else if (a == "--node-cap") node_cap = std::stoull(need("--node-cap"));
        else if (a == "--max-roots") max_roots = std::stoi(need("--max-roots"));
        else if (a == "--controls") controls = need("--controls");
        else if (a == "--gate0") g_gate0_file = need("--gate0");
        else if (a == "--self-audit") g_self_audit = 1;
        else if (a == "--msS-exact-sq") g_msS_exact = 1;
        else if (a == "--hasse-w15-full") g_hasse = 2;
        else if (a == "--hasse-w15-p27") g_hasse = std::max(g_hasse, 1);
        else if (a == "--no-w15-corank2") {
            // accepted for command-line parity: the corank-2 rule is not implemented in v3
        } else if (a == "--mate-sylv-off") g_mate_sylv = 0;
        else if (a == "--corank0-off") g_corank0 = 0;
        else if (a == "--sylv-mask" && i + 1 < argc) g_sylv_mask = std::atoi(argv[++i]);
        else if (a == "--dbg-node" && i + 1 < argc) g_dbg_node = std::strtoull(argv[++i], nullptr, 10);
        else if (a[0] == '-') die("unknown flag " + a);
        else if (file.empty()) file = a;
        else die("extra arg " + a);
    }
    std::printf("ENGINE 1\n");
    rounding_self_test();
    interval_random_test();
    bareiss_self_test();
    f7_self_test();
    border_self_test();
    mod49_343_self_test();
    number_theory_self_test();
    Geo<2>::init();
    Geo<7>::init();
    Geo<11>::init();
    sym_group_self_test();
    std::printf("SELFTEST ok max_bits %d bigint %llu\n", g_max_bits,
                (unsigned long long)g_fallback_bigint);
    g_fallback_bigint = 0;
    g_max_bits = 0;
    int rc = 0;
    if (!g_gate0_file.empty()) {
        rc = run_gate0(g_gate0_file);
    } else if (!controls.empty()) {
        std::printf("CONTROLS_FILE %s\n", controls.c_str());
        require_round(FE_UPWARD, "controls-iv");
        rc = run_controls(controls);
        require_round(FE_TONEAREST, "controls-restore");
    } else {
        if (file.empty()) die("need a roots file or --controls");
        int mode_id = parse_mode(mode);
        if (order != "k3" && order != "r0r1" && order != "tri" && order != "d1") die("order");
        std::printf("MODE %s\nORDER %s\nFILE %s\nSELF_AUDIT %d\n", mode.c_str(), order.c_str(),
                    file.c_str(), g_self_audit);
        run_search(file, mode_id, order, max_depth, node_cap, max_roots);
    }
    std::printf("EXIT %d\n", rc);
    return rc;
}
