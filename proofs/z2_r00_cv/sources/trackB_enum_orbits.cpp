// Independent line-0 orbit enumeration for r00 (K = empty), trackB.
// Method: list EVERY labelled Q (2-regular loopless multigraph on 12 orbits, mate multiplicity <= 1),
// sort the keys, then peel off orbits of G_eff (permutations of the 6 bases x mate swaps, order
// 46080) with a visited bitmap. Signs S are then orbit-reduced under Stab(Q).
// No code shared with the catalog generator or the engines.
//   orbits enum  > reps.txt          (all (Q,S) orbit representatives before any PSD filter)
//   orbits canon < blocks.txt > keys (canonical form of given (Q,S) blocks: 288 ints per line)
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <string>
#include <vector>
typedef unsigned __int128 u128;
using Mat = std::array<std::array<int8_t, 12>, 12>;

static std::vector<std::array<int, 12>> group_elems() {
    std::vector<std::array<int, 12>> G;
    int p[6] = {0, 1, 2, 3, 4, 5};
    do {
        for (int f = 0; f < 64; ++f) {
            std::array<int, 12> s{};
            for (int c = 0; c < 6; ++c)
                for (int b = 0; b < 2; ++b) s[2 * c + b] = 2 * p[c] + (b ^ ((f >> c) & 1));
            G.push_back(s);
        }
    } while (std::next_permutation(p, p + 6));
    return G;
}

static int bitpos[12][12], width[12][12];
static void init_pos() {
    int at = 0;
    for (int i = 0; i < 12; ++i)
        for (int j = i + 1; j < 12; ++j) {
            int w = ((i ^ 1) == j) ? 1 : 2;
            bitpos[i][j] = bitpos[j][i] = at;
            width[i][j] = width[j][i] = w;
            at += w;
        }
    if (at > 128) std::abort();
}

struct Edge { int u, v, m; };
static std::vector<u128> keys;
static int deg[12];

// lowest vertex u with deficiency; choose multiplicities toward v = from..11 in increasing order
static void rec(int u, int from, u128 key) {
    while (u < 12 && deg[u] == 2) { ++u; from = u + 1; }
    if (u == 12) { keys.push_back(key); return; }
    for (int v = std::max(from, u + 1); v < 12; ++v) {
        int cap = ((u ^ 1) == v) ? 1 : 2;
        for (int m = 1; m <= cap; ++m) {
            if (deg[u] + m > 2 || deg[v] + m > 2) break;
            deg[u] += m; deg[v] += m;
            rec(u, v + 1, key | ((u128)m << bitpos[u][v]));
            deg[u] -= m; deg[v] -= m;
        }
    }
}

static int edges_of(u128 k, Edge* e) {
    int n = 0;
    for (int i = 0; i < 12; ++i)
        for (int j = i + 1; j < 12; ++j) {
            int m = (int)((k >> bitpos[i][j]) & ((1u << width[i][j]) - 1));
            if (m) e[n++] = {i, j, m};
        }
    return n;
}

static std::string flat(const Mat& Q, const Mat& S) {
    std::string r;
    r.reserve(288);
    for (int i = 0; i < 12; ++i) for (int j = 0; j < 12; ++j) r.push_back((char)(Q[i][j] + 1));
    for (int i = 0; i < 12; ++i) for (int j = 0; j < 12; ++j) r.push_back((char)(S[i][j] + 2));
    return r;
}

static std::string canon(const Mat& Q, const Mat& S, const std::vector<std::array<int, 12>>& G) {
    std::string best;
    for (const auto& s : G) {
        Mat q{}, t{};
        for (int i = 0; i < 12; ++i)
            for (int j = 0; j < 12; ++j) { q[s[i]][s[j]] = Q[i][j]; t[s[i]][s[j]] = S[i][j]; }
        std::string f = flat(q, t);
        if (best.empty() || f < best) best = f;
    }
    return best;
}

static void print_key(const std::string& c) {
    for (int i = 0; i < 288; ++i) std::printf("%d%c", (int)c[i] - (i < 144 ? 1 : 2), i == 287 ? '\n' : ' ');
}

int main(int argc, char** argv) {
    init_pos();
    auto G = group_elems();
    std::string mode = argc > 1 ? argv[1] : "";
    if (mode == "canon") {
        // input: records of 288 ints (Q row-major then S row-major)
        while (true) {
            Mat Q{}, S{};
            int x;
            if (std::scanf("%d", &x) != 1) break;
            Q[0][0] = (int8_t)x;
            for (int i = 1; i < 288; ++i) {
                if (std::scanf("%d", &x) != 1) { std::fprintf(stderr, "short record\n"); return 1; }
                (i < 144 ? Q[i / 12][i % 12] : S[(i - 144) / 12][(i - 144) % 12]) = (int8_t)x;
            }
            print_key(canon(Q, S, G));
        }
        return 0;
    }
    if (mode == "count") {
        // direct count over every labelled Q: those whose Q = 1 edges form only even cycles
        keys.reserve(58000000);
        rec(0, 1, 0);
        unsigned long long even = 0;
        for (u128 k : keys) {
            Edge e[24];
            int ne = edges_of(k, e), par[12], col[12];
            for (int i = 0; i < 12; ++i) { par[i] = i; col[i] = 0; }
            auto find = [&](int x) { int c = 0; while (par[x] != x) { c ^= col[x]; x = par[x]; } return std::pair<int, int>(x, c); };
            bool bip = true;
            for (int a = 0; a < ne; ++a) {
                if (e[a].m != 1) continue;
                auto u = find(e[a].u), v = find(e[a].v);
                if (u.first == v.first) { if (u.second == v.second) bip = false; }
                else { par[u.first] = v.first; col[u.first] = u.second ^ v.second ^ 1; }
            }
            if (bip) ++even;
        }
        std::printf("labelled_Q_all %zu\nlabelled_Q_even_cycles_only %llu\n", keys.size(), even);
        return 0;
    }
    if (mode != "enum") return 2;
    keys.reserve(43000000);
    rec(0, 1, 0);
    std::fprintf(stderr, "group_order %zu\nlabelled_Q %zu\n", G.size(), keys.size());
    std::sort(keys.begin(), keys.end());
    if (std::adjacent_find(keys.begin(), keys.end()) != keys.end()) { std::fprintf(stderr, "duplicate\n"); return 1; }
    std::vector<bool> seen(keys.size(), false);
    unsigned long long qorb = 0, qsum = 0, qs_orb = 0, qs_lab = 0, q_odd = 0, even_lab = 0;
    for (size_t idx = 0; idx < keys.size(); ++idx) {
        if (seen[idx]) continue;
        u128 k = keys[idx];
        Edge e[24];
        int ne = edges_of(k, e);
        unsigned long long osz = 0;
        std::vector<int> stab;
        for (size_t g = 0; g < G.size(); ++g) {
            u128 img = 0;
            for (int a = 0; a < ne; ++a) img |= (u128)e[a].m << bitpos[G[g][e[a].u]][G[g][e[a].v]];
            if (img == k) { stab.push_back((int)g); }
            auto it = std::lower_bound(keys.begin(), keys.end(), img);
            if (it == keys.end() || *it != img) { std::fprintf(stderr, "image not listed\n"); return 1; }
            size_t j = it - keys.begin();
            if (!seen[j]) { seen[j] = true; ++osz; }
        }
        if (osz * stab.size() != G.size()) { std::fprintf(stderr, "orbit-stabilizer mismatch\n"); return 1; }
        ++qorb; qsum += osz;
        Mat Q{};
        for (int a = 0; a < ne; ++a) Q[e[a].u][e[a].v] = Q[e[a].v][e[a].u] = (int8_t)e[a].m;
        // Q = 1 edges form disjoint cycles; S alternates along each (row sum 0) -> even length only
        std::vector<std::vector<std::pair<int, int>>> cyc;
        bool used[12][12] = {};
        bool odd = false;
        for (int s = 0; s < 12; ++s)
            for (int t = 0; t < 12; ++t) {
                if (Q[s][t] != 1 || used[s][t]) continue;
                std::vector<std::pair<int, int>> c;
                int prev = s, cur = t;
                used[s][t] = used[t][s] = true;
                c.push_back({s, t});
                while (cur != s) {
                    int nx = -1;
                    for (int w = 0; w < 12; ++w) if (Q[cur][w] == 1 && w != prev && !used[cur][w]) { nx = w; break; }
                    if (nx < 0) std::abort();
                    used[cur][nx] = used[nx][cur] = true;
                    c.push_back({cur, nx});
                    prev = cur; cur = nx;
                }
                if (c.size() & 1) odd = true;
                cyc.push_back(c);
            }
        if (odd) { ++q_odd; continue; }
        even_lab += osz;
        std::set<std::string> done;
        for (unsigned m = 0; m < (1u << cyc.size()); ++m) {
            Mat S{};
            for (size_t c = 0; c < cyc.size(); ++c) {
                int sg = ((m >> c) & 1) ? -1 : 1;
                for (auto& pr : cyc[c]) { S[pr.first][pr.second] = S[pr.second][pr.first] = (int8_t)sg; sg = -sg; }
            }
            if (done.count(flat(Q, S))) continue;
            unsigned long long sorb = 0;
            for (int g : stab) {
                Mat t{};
                for (int i = 0; i < 12; ++i) for (int j = 0; j < 12; ++j) t[G[g][i]][G[g][j]] = S[i][j];
                if (done.insert(flat(Q, t)).second) ++sorb;
            }
            ++qs_orb; qs_lab += sorb * osz;
            std::printf("%llu %llu ", (unsigned long long)(sorb * osz), qorb - 1);
            print_key(canon(Q, S, G));
        }
    }
    std::fprintf(stderr, "Q_even_orbit_labelled_sum %llu\n", even_lab);
    std::fprintf(stderr, "Q_orbits %llu\nQ_orbit_size_sum %llu\nQ_orbits_with_odd_cycle %llu\nQS_orbits %llu\nQS_labelled %llu\n",
                 qorb, qsum, q_odd, qs_orb, qs_lab);
    return 0;
}
