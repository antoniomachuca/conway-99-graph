#ifndef SEARCH_CORE_H
#define SEARCH_CORE_H

#include <vector>
#include <string>
#include <cstdint>
#include <chrono>
#include <random>
#include <iostream>
#include <algorithm>
#include <sstream>
#include <iomanip>
#include <map>
#include <set>

namespace z2_search {

struct QuotientInstance {
    int m = 7;             // number of matching edges (7 for Conway, 11 for Gamma3/4)
    int no = 42;           // number of orbits = m * (m - 1)
    int k = 14;            // degree = 2 * m
    std::string name;

    // Incidence matrix E: m x no (E[v][o] = 1 if orbit o meets matching edge v)
    std::vector<std::vector<int>> E;

    // Orbit intersection matrix Mq: no x no (Mq[o][o'] = sum_v E[v][o] * E[v][o'])
    std::vector<std::vector<int>> Mq;

    // Fixed kind-2 partners: kind2_partner[o] = p means Q(o, p) = 2 is required. (-1 if none)
    std::vector<int> kind2_partner;

    // Forbidden partners: forbidden_partner[o][p] = true means Q(o, p) cannot be 2
    std::vector<std::vector<bool>> forbidden_partner;

    // Automorphism group permutations on {0 .. no-1}
    std::vector<std::vector<int>> G_r;
    std::vector<std::vector<int>> pi_inv; // inverse permutations

    // Precomputed edge lists: edges_of[o] = {v1, v2}
    std::vector<std::vector<int>> edges_of;

    void compute_derived_tables();

    static QuotientInstance create_conway(const std::string& ktype_name);
    static QuotientInstance load_from_json(const std::string& json_str);
    static QuotientInstance load_from_file(const std::string& filepath);
};

struct SearchConfig {
    enum Mode { MODE_SOLVE, MODE_COUNT, MODE_PROBE };
    Mode mode = MODE_SOLVE;
    int max_depth = 42;
    double timeout_seconds = 1800.0;
    int num_samples = 100;
    uint64_t random_seed = 20261101ULL;
    bool verbose = false;
};

struct ProbeWalkResult {
    int termination_depth = 0;
    std::vector<int> branching_factors;
    double tree_nodes = 0.0;
};

struct SearchResult {
    uint64_t nodes_visited = 0;
    uint64_t solutions_found = 0;
    std::vector<uint64_t> depth_counts;
    double knuth_estimate = 0.0;
    std::string status = "UNSAT";
    double elapsed_seconds = 0.0;
    std::vector<std::vector<uint8_t>> solution_Q;

    // Milestone 3 Sizing Extensions
    double tree_nodes_estimate = 0.0;
    double tree_nodes_median = 0.0;
    std::vector<int> termination_counts;
    std::vector<double> avg_branching_factors;
    std::vector<double> depth_nodes_estimate;
    std::vector<ProbeWalkResult> probe_walks;

    std::string to_json() const;
};

class SearchEngine {
public:
    SearchEngine(const QuotientInstance& instance, const SearchConfig& cfg);

    SearchResult run();

private:
    QuotientInstance inst;
    SearchConfig config;
    SearchResult result;
    std::chrono::steady_clock::time_point start_time;
    std::mt19937_64 rng;

    // State matrix Q (no x no)
    std::vector<std::vector<uint8_t>> Q;
    // Partner mapping: partner[o] = p if Q(o, p) == 2, else -1
    std::vector<int> partner;

    // Dynamic dot product accumulator: dot_prod[i][j] = sum_{w} Q[i][w] * Q[j][w]
    std::vector<std::vector<int>> dot_prod;
    // Dynamic block sum accumulator: block_sum[i][v] = sum_{w} E[v][w] * Q[i][w]
    std::vector<std::vector<int>> block_sum;

    bool check_timeout();

    void solve_dfs(int depth);
    void count_dfs(int depth);
    ProbeWalkResult probe_walk(int sample_idx);

    std::vector<std::vector<uint8_t>> generate_row_candidates(int d);
    bool is_canonical(int d, const std::vector<uint8_t>& row) const;

    // Helper for generating combinations of ones
    void find_ones_combinations(
        int d, int p,
        const std::vector<int>& eligible_cols,
        const std::vector<std::vector<int>>& rem_block_cap,
        const std::vector<std::vector<int>>& rem_dot_cap,
        int idx, int rem_ones,
        std::vector<int>& current_ones,
        std::vector<int>& req_block,
        std::vector<int>& req_dot,
        std::vector<std::vector<uint8_t>>& out_candidates
    );
};

} // namespace z2_search

#endif // SEARCH_CORE_H
