#include "search_core.h"
#include <fstream>
#include <cmath>
#include <cassert>

namespace z2_search {

void QuotientInstance::compute_derived_tables() {
    edges_of.assign(no, std::vector<int>());
    for (int o = 0; o < no; ++o) {
        for (int v = 0; v < m; ++v) {
            if (E[v][o]) {
                edges_of[o].push_back(v);
            }
        }
    }

    if (Mq.empty()) {
        Mq.assign(no, std::vector<int>(no, 0));
        for (int i = 0; i < no; ++i) {
            for (int j = 0; j < no; ++j) {
                int sum = 0;
                for (int v = 0; v < m; ++v) {
                    sum += E[v][i] * E[v][j];
                }
                Mq[i][j] = sum;
            }
        }
    }

    pi_inv.assign(G_r.size(), std::vector<int>(no, 0));
    for (size_t idx = 0; idx < G_r.size(); ++idx) {
        for (int o = 0; o < no; ++o) {
            pi_inv[idx][G_r[idx][o]] = o;
        }
    }
}

QuotientInstance QuotientInstance::create_conway(const std::string& ktype_name) {
    QuotientInstance inst;
    inst.name = ktype_name;
    inst.m = 7;
    inst.no = 42;
    inst.k = 14;

    // Lean NE_PAIRS: 84 pairs (a, b) with 0 <= a < b < 14 and a // 2 != b // 2
    std::vector<std::pair<int, int>> ne_pairs;
    std::map<std::pair<int, int>, int> pair_idx;
    for (int a = 0; a < 14; ++a) {
        for (int b = a + 1; b < 14; ++b) {
            if (a / 2 != b / 2) {
                pair_idx[{a, b}] = ne_pairs.size();
                ne_pairs.push_back({a, b});
            }
        }
    }
    assert(ne_pairs.size() == 84);

    // REP_TAB: 42 indices of ne_pairs whose smaller point is even
    const int rep_tab_data[42] = {
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
        44, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81
    };

    std::vector<int> rep_tab(rep_tab_data, rep_tab_data + 42);

    // Orbit mapping for all 84 pairs: orb_tab[y] in [0, 41]
    auto twin14 = [](int a) { return 2 * (a / 2) + (1 - a % 2); };
    auto flip84 = [&](int y) {
        int p = ne_pairs[y].first;
        int q = ne_pairs[y].second;
        int tp = twin14(p);
        int tq = twin14(q);
        if (tp > tq) std::swap(tp, tq);
        return pair_idx[{tp, tq}];
    };

    std::vector<int> orb_tab(84, 0);
    for (int o = 0; o < 42; ++o) {
        int y = rep_tab[o];
        orb_tab[y] = o;
        orb_tab[flip84(y)] = o;
    }

    // Build incidence matrix E: 7 x 42
    inst.E.assign(7, std::vector<int>(42, 0));
    for (int o = 0; o < 42; ++o) {
        auto [p, q] = ne_pairs[rep_tab[o]];
        inst.E[p / 2][o] = 1;
        inst.E[q / 2][o] = 1;
    }

    inst.kind2_partner.assign(42, -1);
    inst.forbidden_partner.assign(42, std::vector<bool>(42, false));

    // Edge-pairs definition
    // 21 edge-pairs c = {e1t[c], e2t[c]}
    const int e1t[21] = {0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 5};
    const int e2t[21] = {1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 3, 4, 5, 6, 4, 5, 6, 5, 6, 6};

    std::set<int> K;
    if (ktype_name == "r02") {
        K = {0, 6}; // P3: {0, 1} and {1, 2}
    } else if (ktype_name == "r18") {
        K = {0, 6, 11, 15, 18}; // P6
    } else if (ktype_name == "r19") {
        K = {0, 6, 11, 15, 20}; // P5 + P2
    } else if (ktype_name == "kdeg3") {
        K = {0, 1, 2}; // Claw at vertex 0: {0, 1}, {0, 2}, {0, 3} (Degree 3)
    } else if (ktype_name == "r01") {
        K = {0}; // P2
    } else if (ktype_name == "r00") {
        K = {}; // Empty K
    }

    for (int c = 0; c < 21; ++c) {
        int o1 = 2 * c;
        int o2 = 2 * c + 1;
        if (K.count(c)) {
            inst.kind2_partner[o1] = o2;
            inst.kind2_partner[o2] = o1;
        } else {
            inst.forbidden_partner[o1][o2] = true;
            inst.forbidden_partner[o2][o1] = true;
        }
    }

    // Build automorphism group G_r = Stab_{Z_2 wr S_7}(K)
    // Permutations sigma of {0 .. 6} that map K-edges to K-edges
    std::vector<int> sigma = {0, 1, 2, 3, 4, 5, 6};
    do {
        // Check if sigma preserves K
        bool k_preserved = true;
        for (int c : K) {
            int u = sigma[e1t[c]];
            int v = sigma[e2t[c]];
            if (u > v) std::swap(u, v);
            bool found = false;
            for (int c2 : K) {
                if (e1t[c2] == u && e2t[c2] == v) {
                    found = true;
                    break;
                }
            }
            if (!found) {
                k_preserved = false;
                break;
            }
        }
        if (!k_preserved) continue;

        // Iterate over all 128 swap patterns
        for (int mask = 0; mask < 128; ++mask) {
            int swaps[7];
            for (int v = 0; v < 7; ++v) {
                swaps[v] = (mask >> v) & 1;
            }

            // Construct permutation on 14 points
            int pi[14];
            for (int a = 0; a < 14; ++a) {
                int v = a / 2;
                int b = a % 2;
                pi[a] = 2 * sigma[v] + (b ^ swaps[v]);
            }

            // Compute induced action on the 42 orbits
            std::vector<int> tau(42);
            for (int o = 0; o < 42; ++o) {
                auto [p, q] = ne_pairs[rep_tab[o]];
                int pip = pi[p];
                int piq = pi[q];
                if (pip > piq) std::swap(pip, piq);
                int y_img = pair_idx[{pip, piq}];
                tau[o] = orb_tab[y_img];
            }
            inst.G_r.push_back(tau);
        }
    } while (std::next_permutation(sigma.begin(), sigma.end()));

    inst.compute_derived_tables();
    return inst;
}

QuotientInstance QuotientInstance::load_from_json(const std::string& json_str) {
    QuotientInstance inst;
    // Simple custom JSON parser for QuotientInstance
    auto find_int = [&](const std::string& key, int default_val) -> int {
        size_t pos = json_str.find("\"" + key + "\"");
        if (pos == std::string::npos) return default_val;
        size_t colon = json_str.find(":", pos);
        return std::stoi(json_str.substr(colon + 1));
    };

    inst.m = find_int("m", 7);
    inst.no = find_int("no", inst.m * (inst.m - 1));
    inst.k = find_int("k", 2 * inst.m);

    // Parse E matrix
    size_t e_pos = json_str.find("\"E\"");
    if (e_pos != std::string::npos) {
        inst.E.assign(inst.m, std::vector<int>(inst.no, 0));
        size_t start = json_str.find("[", e_pos);
        size_t end = json_str.find("]]", start);
        std::string sub = json_str.substr(start, end - start + 2);
        
        // Read tokens
        int row = 0, col = 0;
        bool in_number = false;
        int current_num = 0;
        for (char ch : sub) {
            if (std::isdigit(ch)) {
                current_num = current_num * 10 + (ch - '0');
                in_number = true;
            } else {
                if (in_number) {
                    if (row < inst.m && col < inst.no) {
                        inst.E[row][col] = current_num;
                    }
                    col++;
                    current_num = 0;
                    in_number = false;
                }
                if (ch == ']') {
                    row++;
                    col = 0;
                }
            }
        }
    }

    inst.kind2_partner.assign(inst.no, -1);
    inst.forbidden_partner.assign(inst.no, std::vector<bool>(inst.no, false));

    auto parse_int_list = [&](const std::string& key) -> std::vector<int> {
        std::vector<int> res;
        size_t pos = json_str.find("\"" + key + "\"");
        if (pos == std::string::npos) return res;
        size_t start = json_str.find("[", pos);
        size_t end = json_str.find("]", start);
        if (start == std::string::npos || end == std::string::npos) return res;
        std::string sub = json_str.substr(start + 1, end - start - 1);
        int current_num = 0;
        bool in_number = false;
        bool negative = false;
        for (char ch : sub) {
            if (ch == '-') {
                negative = true;
            } else if (std::isdigit(ch)) {
                current_num = current_num * 10 + (ch - '0');
                in_number = true;
            } else {
                if (in_number) {
                    res.push_back(negative ? -current_num : current_num);
                    current_num = 0;
                    in_number = false;
                    negative = false;
                }
            }
        }
        if (in_number) {
            res.push_back(negative ? -current_num : current_num);
        }
        return res;
    };

    std::vector<int> k_orbs = parse_int_list("k_orbits");
    std::vector<int> mates = parse_int_list("mate");
    if (!k_orbs.empty() && mates.size() == (size_t)inst.no) {
        std::set<int> k_set(k_orbs.begin(), k_orbs.end());
        for (int o : k_orbs) {
            if (o < inst.no && mates[o] < inst.no) {
                inst.kind2_partner[o] = mates[o];
            }
        }
        for (int o = 0; o < inst.no; ++o) {
            if (!k_set.count(o) && mates[o] < inst.no) {
                inst.forbidden_partner[o][mates[o]] = true;
            }
        }
    } else {
        std::vector<int> kp = parse_int_list("kind2_partner");
        if (kp.size() == (size_t)inst.no) {
            inst.kind2_partner = kp;
        }
    }

    // Parse fixed_prefix matrix if present
    size_t fp_pos = json_str.find("\"fixed_prefix\"");
    if (fp_pos != std::string::npos) {
        size_t start = json_str.find("[", fp_pos);
        if (start != std::string::npos) {
            size_t end = json_str.find("]]", start);
            if (end != std::string::npos) {
                std::string sub = json_str.substr(start, end - start + 2);
                std::vector<uint8_t> current_row;
                int current_num = 0;
                bool in_number = false;
                for (char ch : sub) {
                    if (std::isdigit(ch)) {
                        current_num = current_num * 10 + (ch - '0');
                        in_number = true;
                    } else {
                        if (in_number) {
                            current_row.push_back((uint8_t)current_num);
                            current_num = 0;
                            in_number = false;
                        }
                        if (ch == ']') {
                            if (!current_row.empty()) {
                                inst.fixed_prefix.push_back(current_row);
                                current_row.clear();
                            }
                        }
                    }
                }
            }
        }
    }

    inst.compute_derived_tables();
    return inst;
}

QuotientInstance QuotientInstance::load_from_file(const std::string& filepath) {
    std::ifstream file(filepath);
    if (!file.is_open()) {
        throw std::runtime_error("Could not open instance file: " + filepath);
    }
    std::string content((std::istreambuf_iterator<char>(file)), std::istreambuf_iterator<char>());
    return load_from_json(content);
}

std::string SearchResult::to_json() const {
    std::ostringstream ss;
    ss << "{\n";
    ss << "  \"nodes_visited\": " << nodes_visited << ",\n";
    ss << "  \"solutions_found\": " << solutions_found << ",\n";
    ss << "  \"depth_counts\": [";
    for (size_t i = 0; i < depth_counts.size(); ++i) {
        ss << depth_counts[i] << (i + 1 < depth_counts.size() ? ", " : "");
    }
    ss << "],\n";
    ss << std::fixed << std::setprecision(6);
    ss << "  \"knuth_estimate\": " << knuth_estimate << ",\n";
    ss << "  \"status\": \"" << status << "\",\n";
    ss << "  \"elapsed_seconds\": " << elapsed_seconds;
    if (solutions_found > 0 && !solution_Q.empty()) {
        ss << ",\n  \"solution_Q\": [";
        for (size_t r = 0; r < solution_Q.size(); ++r) {
            ss << (r > 0 ? ",\n    [" : "\n    [");
            for (size_t c = 0; c < solution_Q[r].size(); ++c) {
                ss << (int)solution_Q[r][c] << (c + 1 < solution_Q[r].size() ? ", " : "");
            }
            ss << "]";
        }
        ss << "\n  ]";
    }
    ss << "\n}";
    return ss.str();
}

SearchEngine::SearchEngine(const QuotientInstance& instance, const SearchConfig& cfg)
    : inst(instance), config(cfg), rng(cfg.random_seed) {
    Q.assign(inst.no, std::vector<uint8_t>(inst.no, 0));
    partner.assign(inst.no, -1);
    dot_prod.assign(inst.no, std::vector<int>(inst.no, 0));
    block_sum.assign(inst.no, std::vector<int>(inst.m, 0));
    result.depth_counts.assign(inst.no + 1, 0);
}

bool SearchEngine::check_timeout() {
    auto now = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(now - start_time).count();
    if (elapsed >= config.timeout_seconds) {
        result.status = "TIMEOUT";
        return true;
    }
    return false;
}

SearchResult SearchEngine::run() {
    start_time = std::chrono::steady_clock::now();
    comb_count = 0;

    int start_depth = 0;
    if (config.mode != SearchConfig::MODE_CHECK && !inst.fixed_prefix.empty()) {
        start_depth = inst.fixed_prefix.size();
        for (int r = 0; r < start_depth; ++r) {
            result.depth_counts[r] = 1;
            int p = -1;
            for (int w = 0; w < inst.no; ++w) {
                uint8_t val = inst.fixed_prefix[r][w];
                Q[r][w] = val;
                Q[w][r] = val;
                if (val == 2) p = w;
            }
            partner[r] = p;
            if (p >= 0) partner[p] = r;
        }
    }

    if (config.mode == SearchConfig::MODE_SOLVE) {
        solve_dfs(start_depth);
        if (result.status != "TIMEOUT") {
            result.status = (result.solutions_found > 0) ? "COMPLETED" : "UNSAT";
        }
    } else if (config.mode == SearchConfig::MODE_COUNT) {
        count_dfs(start_depth);
        if (result.status != "TIMEOUT") {
            result.status = (result.solutions_found > 0) ? "COMPLETED" : "UNSAT";
        }
    } else if (config.mode == SearchConfig::MODE_PROBE) {
        double total_w = 0.0;
        for (int s = 0; s < config.num_samples; ++s) {
            if (check_timeout() || result.status == "TIMEOUT") break;
            total_w += probe_walk();
        }
        result.knuth_estimate = (config.num_samples > 0) ? (total_w / config.num_samples) : 0.0;
        if (result.status != "TIMEOUT") {
            result.status = "COMPLETED";
        }
    } else if (config.mode == SearchConfig::MODE_CHECK) {
        bool all_ok = true;
        for (size_t d = 0; d < inst.fixed_prefix.size(); ++d) {
            if (check_timeout() || result.status == "TIMEOUT") {
                all_ok = false;
                break;
            }
            std::string err_msg;
            if (!verify_row_pruning(d, inst.fixed_prefix[d], err_msg)) {
                result.status = "PRUNING_FAILURE: row " + std::to_string(d) + " (" + err_msg + ")";
                result.depth_counts[d] = 0;
                all_ok = false;
                break;
            }
            result.depth_counts[d] = 1;
            int p = -1;
            for (int w = 0; w < inst.no; ++w) {
                uint8_t val = inst.fixed_prefix[d][w];
                Q[d][w] = val;
                Q[w][d] = val;
                if (val == 2) p = w;
            }
            partner[d] = p;
            if (p >= 0) partner[p] = d;
        }
        if (all_ok) {
            result.status = "VERIFIED";
            result.solutions_found = 1;
        }
    }

    auto now = std::chrono::steady_clock::now();
    result.elapsed_seconds = std::chrono::duration<double>(now - start_time).count();
    return result;
}

void SearchEngine::solve_dfs(int depth) {
    if (check_timeout() || result.status == "TIMEOUT") return;
    result.nodes_visited++;
    result.depth_counts[depth]++;

    if (depth == inst.no) {
        result.solutions_found++;
        result.solution_Q = Q;
        return;
    }
    if (depth == config.max_depth) {
        return;
    }

    auto candidates = generate_row_candidates(depth);
    for (const auto& row : candidates) {
        if (check_timeout() || result.status == "TIMEOUT") break;

        // Apply row at depth
        int p = -1;
        for (int w = 0; w < inst.no; ++w) {
            Q[depth][w] = row[w];
            Q[w][depth] = row[w];
            if (row[w] == 2) p = w;
        }
        partner[depth] = p;
        if (p >= 0) partner[p] = depth;

        solve_dfs(depth + 1);

        // Backtrack
        if (p >= 0) partner[p] = -1;
        partner[depth] = -1;
        for (int w = depth; w < inst.no; ++w) {
            Q[depth][w] = 0;
            Q[w][depth] = 0;
        }

        if (check_timeout() || result.status == "TIMEOUT") break;
        if (result.solutions_found > 0) return; // return on first solution in solve mode
    }
}

void SearchEngine::count_dfs(int depth) {
    if (check_timeout() || result.status == "TIMEOUT") return;
    result.nodes_visited++;
    result.depth_counts[depth]++;

    if (depth == inst.no) {
        result.solutions_found++;
        return;
    }
    if (depth == config.max_depth) {
        return;
    }

    auto candidates = generate_row_candidates(depth);
    for (const auto& row : candidates) {
        if (check_timeout() || result.status == "TIMEOUT") break;

        int p = -1;
        for (int w = 0; w < inst.no; ++w) {
            Q[depth][w] = row[w];
            Q[w][depth] = row[w];
            if (row[w] == 2) p = w;
        }
        partner[depth] = p;
        if (p >= 0) partner[p] = depth;

        count_dfs(depth + 1);

        if (p >= 0) partner[p] = -1;
        partner[depth] = -1;
        for (int w = depth; w < inst.no; ++w) {
            Q[depth][w] = 0;
            Q[w][depth] = 0;
        }

        if (check_timeout() || result.status == "TIMEOUT") break;
    }
}

double SearchEngine::probe_walk() {
    int d = 0;
    double weight = 1.0;
    std::vector<int> walk_partners(inst.no, -1);

    while (d < config.max_depth && d < inst.no) {
        if (check_timeout() || result.status == "TIMEOUT") break;
        result.nodes_visited++;
        result.depth_counts[d]++;

        auto candidates = generate_row_candidates(d);
        if (candidates.empty()) {
            // Dead end reached
            // Clean up assigned rows in Q
            for (int r = 0; r < d; ++r) {
                if (walk_partners[r] >= 0) partner[walk_partners[r]] = -1;
                partner[r] = -1;
                for (int c = 0; c < inst.no; ++c) {
                    Q[r][c] = 0;
                    Q[c][r] = 0;
                }
            }
            return 0.0;
        }

        int b = candidates.size();
        weight *= b;

        std::uniform_int_distribution<int> dist(0, b - 1);
        int choice = dist(rng);
        const auto& chosen_row = candidates[choice];

        int p = -1;
        for (int w = 0; w < inst.no; ++w) {
            Q[d][w] = chosen_row[w];
            Q[w][d] = chosen_row[w];
            if (chosen_row[w] == 2) p = w;
        }
        partner[d] = p;
        walk_partners[d] = p;
        if (p >= 0) partner[p] = d;

        d++;
    }

    // Clean up
    for (int r = 0; r < d; ++r) {
        if (walk_partners[r] >= 0) partner[walk_partners[r]] = -1;
        partner[r] = -1;
        for (int c = 0; c < inst.no; ++c) {
            Q[r][c] = 0;
            Q[c][r] = 0;
        }
    }

    return weight;
}

bool SearchEngine::is_canonical(int d, const std::vector<uint8_t>& row) const {
    if (inst.G_r.empty()) return true;

    for (size_t idx = 0; idx < inst.G_r.size(); ++idx) {
        const auto& pi = inst.G_r[idx];
        const auto& pinv = inst.pi_inv[idx];

        // Check if pi fixes rows 0 .. d-1 pointwise
        bool fixes_prefix = true;
        for (int j = 0; j < d; ++j) {
            if (pi[j] != j) {
                fixes_prefix = false;
                break;
            }
        }
        if (!fixes_prefix) continue;

        // pi must preserve the actual content of all previous rows 0 .. d-1
        bool preserves_content = true;
        for (int j = 0; j < d; ++j) {
            for (int w = 0; w < inst.no; ++w) {
                if (Q[j][pinv[w]] != Q[j][w]) {
                    preserves_content = false;
                    break;
                }
            }
            if (!preserves_content) break;
        }
        if (!preserves_content) continue;

        if (pi[d] != d) continue;

        // Compare pi(row) with row lexicographically
        for (int w = 0; w < inst.no; ++w) {
            uint8_t trans_val = row[pinv[w]];
            if (trans_val < row[w]) return false; // not canonical
            if (trans_val > row[w]) break;
        }
    }
    return true;
}

std::vector<std::vector<uint8_t>> SearchEngine::generate_row_candidates(int d) {
    std::vector<std::vector<uint8_t>> valid_candidates;
    if (check_timeout() || result.status == "TIMEOUT") return valid_candidates;

    // Check prefix consistency for row d
    int cnt_2 = 0;
    int cnt_1 = 0;
    for (int j = 0; j < d; ++j) {
        if (Q[d][j] == 2) cnt_2++;
        else if (Q[d][j] == 1) cnt_1++;
    }
    if (cnt_2 > 1) return valid_candidates;
    if (cnt_1 > inst.k - 4) return valid_candidates;

    // Target block sums (Ue)
    std::vector<int> target_block(inst.m, 0);
    std::vector<int> cur_block(inst.m, 0);
    for (int v = 0; v < inst.m; ++v) {
        target_block[v] = 4 - 2 * inst.E[v][d];
        for (int j = 0; j < d; ++j) {
            cur_block[v] += inst.E[v][j] * Q[d][j];
        }
        if (cur_block[v] > target_block[v]) return valid_candidates;
    }

    // Target dot products (U) with previous rows j < d
    std::vector<int> target_dot(d, 0);
    std::vector<int> cur_dot(d, 0);
    for (int j = 0; j < d; ++j) {
        target_dot[j] = 4 - inst.Mq[d][j] - Q[d][j];
        if (target_dot[j] < 0) return valid_candidates;
        for (int w = 0; w < d; ++w) {
            cur_dot[j] += Q[d][w] * Q[j][w];
        }
        if (cur_dot[j] > target_dot[j]) return valid_candidates;
    }

    // Determine candidate partner position p
    std::vector<int> partner_choices;
    if (cnt_2 == 1) {
        // Partner already in j < d
        partner_choices.push_back(-1);
    } else {
        if (inst.kind2_partner[d] >= 0) {
            int p = inst.kind2_partner[d];
            if (p < d) {
                // Should have been set in Q[d][p]
                if (Q[d][p] != 2) return valid_candidates;
                partner_choices.push_back(-1);
            } else {
                partner_choices.push_back(p);
            }
        } else {
            // Iterate over all possible p > d
            for (int p = d + 1; p < inst.no; ++p) {
                if (inst.forbidden_partner[d][p]) continue;
                if (partner[p] >= 0) continue; // already partnered
                if (inst.kind2_partner[p] >= 0) continue; // kind-2 fixed elsewhere

                // Check block capacity for p (adds 2 to blocks met by p)
                bool block_ok = true;
                for (int v : inst.edges_of[p]) {
                    if (cur_block[v] + 2 > target_block[v]) {
                        block_ok = false;
                        break;
                    }
                }
                if (!block_ok) continue;

                // Check dot capacity for p (adds 2 * Q[j][p] to dot product with row j)
                bool dot_ok = true;
                for (int j = 0; j < d; ++j) {
                    if (cur_dot[j] + 2 * Q[j][p] > target_dot[j]) {
                        dot_ok = false;
                        break;
                    }
                }
                if (!dot_ok) continue;

                partner_choices.push_back(p);
            }
        }
    }

    for (int p : partner_choices) {
        if (check_timeout() || result.status == "TIMEOUT") break;
        int rem_ones = (inst.k - 4) - cnt_1;
        std::vector<int> req_block = target_block;
        for (int v = 0; v < inst.m; ++v) {
            req_block[v] -= cur_block[v];
            if (p >= 0 && inst.E[v][p]) {
                req_block[v] -= 2;
            }
            if (req_block[v] < 0) goto next_partner;
        }

        {
            // Parity check: each one contributes 2 to block sums
            int sum_req_block = 0;
            for (int v = 0; v < inst.m; ++v) sum_req_block += req_block[v];
            if (sum_req_block != 2 * rem_ones) goto next_partner;
        }

        {
            std::vector<int> req_dot = target_dot;
            for (int j = 0; j < d; ++j) {
                req_dot[j] -= cur_dot[j];
                if (p >= 0) {
                    req_dot[j] -= 2 * Q[j][p];
                }
                if (req_dot[j] < 0) goto next_partner;
            }

            // Find eligible columns for ones
            std::vector<int> eligible_cols;
            for (int col = d + 1; col < inst.no; ++col) {
                if (col == p) continue;
                bool ok = true;
                for (int v : inst.edges_of[col]) {
                    if (req_block[v] <= 0) { ok = false; break; }
                }
                if (!ok) continue;
                for (int j = 0; j < d; ++j) {
                    if (Q[j][col] > 0 && req_dot[j] < Q[j][col]) { ok = false; break; }
                }
                if (!ok) continue;
                eligible_cols.push_back(col);
            }

            if ((int)eligible_cols.size() < rem_ones) goto next_partner;

            int num_el = eligible_cols.size();
            std::vector<std::vector<int>> rem_block_cap(num_el + 1, std::vector<int>(inst.m, 0));
            std::vector<std::vector<int>> rem_dot_cap(num_el + 1, std::vector<int>(d, 0));
            for (int i = num_el - 1; i >= 0; --i) {
                int c = eligible_cols[i];
                rem_block_cap[i] = rem_block_cap[i + 1];
                for (int v : inst.edges_of[c]) rem_block_cap[i][v]++;
                rem_dot_cap[i] = rem_dot_cap[i + 1];
                for (int j = 0; j < d; ++j) rem_dot_cap[i][j] += Q[j][c];
            }

            bool cap_ok = true;
            for (int v = 0; v < inst.m; ++v) {
                if (req_block[v] > rem_block_cap[0][v]) { cap_ok = false; break; }
            }
            if (!cap_ok) goto next_partner;
            for (int j = 0; j < d; ++j) {
                if (req_dot[j] > rem_dot_cap[0][j]) { cap_ok = false; break; }
            }
            if (!cap_ok) goto next_partner;

            if (check_timeout() || result.status == "TIMEOUT") break;
            std::vector<int> current_ones;
            find_ones_combinations(
                d, p, eligible_cols, rem_block_cap, rem_dot_cap, 0, rem_ones,
                current_ones, req_block, req_dot, valid_candidates
            );
            if (result.status == "TIMEOUT") break;
        }
    next_partner:;
    }

    return valid_candidates;
}

void SearchEngine::find_ones_combinations(
    int d, int p,
    const std::vector<int>& eligible_cols,
    const std::vector<std::vector<int>>& rem_block_cap,
    const std::vector<std::vector<int>>& rem_dot_cap,
    int idx, int rem_ones,
    std::vector<int>& current_ones,
    std::vector<int>& req_block,
    std::vector<int>& req_dot,
    std::vector<std::vector<uint8_t>>& out_candidates
) {
    if (result.status == "TIMEOUT") return;
    if ((++comb_count & 4095) == 0 && check_timeout()) return;

    if (rem_ones == 0) {
        for (int v = 0; v < inst.m; ++v) {
            if (req_block[v] != 0) return;
        }
        for (int j = 0; j < d; ++j) {
            if (req_dot[j] != 0) return;
        }

        // Build row
        std::vector<uint8_t> row(inst.no, 0);
        for (int j = 0; j < d; ++j) {
            row[j] = Q[d][j];
        }
        if (p >= 0) {
            row[p] = 2;
        }
        for (int col : current_ones) {
            row[col] = 1;
        }

        if (is_canonical(d, row)) {
            out_candidates.push_back(row);
        }
        return;
    }

    if (idx + rem_ones > (int)eligible_cols.size()) return;

    for (int v = 0; v < inst.m; ++v) {
        if (req_block[v] > rem_block_cap[idx][v]) return;
    }
    for (int j = 0; j < d; ++j) {
        if (req_dot[j] > rem_dot_cap[idx][j]) return;
    }

    int col = eligible_cols[idx];

    // Branch 1: Try setting col = 1
    bool can_pick = true;
    for (int v : inst.edges_of[col]) {
        if (req_block[v] <= 0) { can_pick = false; break; }
    }
    if (can_pick) {
        for (int j = 0; j < d; ++j) {
            if (Q[j][col] > 0 && req_dot[j] < Q[j][col]) {
                can_pick = false;
                break;
            }
        }
    }

    if (can_pick) {
        for (int v : inst.edges_of[col]) req_block[v]--;
        for (int j = 0; j < d; ++j) req_dot[j] -= Q[j][col];
        current_ones.push_back(col);

        find_ones_combinations(
            d, p, eligible_cols, rem_block_cap, rem_dot_cap, idx + 1, rem_ones - 1,
            current_ones, req_block, req_dot, out_candidates
        );

        current_ones.pop_back();
        for (int j = 0; j < d; ++j) req_dot[j] += Q[j][col];
        for (int v : inst.edges_of[col]) req_block[v]++;
        if (result.status == "TIMEOUT") return;
    }

    // Branch 2: Try setting col = 0
    find_ones_combinations(
        d, p, eligible_cols, rem_block_cap, rem_dot_cap, idx + 1, rem_ones,
        current_ones, req_block, req_dot, out_candidates
    );
}

bool SearchEngine::verify_row_pruning(int d, const std::vector<uint8_t>& row, std::string& err_msg) {
    // 1. Prefix counts
    int cnt_2 = 0;
    int cnt_1 = 0;
    for (int j = 0; j < d; ++j) {
        if (Q[d][j] == 2) cnt_2++;
        else if (Q[d][j] == 1) cnt_1++;
    }
    if (cnt_2 > 1) { err_msg = "cnt_2 > 1 in prefix"; return false; }
    if (cnt_1 > inst.k - 4) { err_msg = "cnt_1 > k - 4 in prefix"; return false; }

    // 2. Block sums (Ue)
    std::vector<int> target_block(inst.m, 0);
    std::vector<int> cur_block(inst.m, 0);
    for (int v = 0; v < inst.m; ++v) {
        target_block[v] = 4 - 2 * inst.E[v][d];
        for (int j = 0; j < d; ++j) {
            cur_block[v] += inst.E[v][j] * Q[d][j];
        }
        if (cur_block[v] > target_block[v]) {
            err_msg = "cur_block > target_block"; return false;
        }
    }

    // 3. Dot products (U) with previous rows j < d
    std::vector<int> target_dot(d, 0);
    std::vector<int> cur_dot(d, 0);
    for (int j = 0; j < d; ++j) {
        target_dot[j] = 4 - inst.Mq[d][j] - Q[d][j];
        if (target_dot[j] < 0) { err_msg = "target_dot < 0"; return false; }
        for (int w = 0; w < d; ++w) {
            cur_dot[j] += Q[d][w] * Q[j][w];
        }
        if (cur_dot[j] > target_dot[j]) {
            err_msg = "cur_dot > target_dot"; return false;
        }
    }

    // 4. Partner check
    int true_p = -1;
    for (int w = 0; w < inst.no; ++w) {
        if (row[w] == 2) { true_p = w; break; }
    }
    if (true_p < 0) { err_msg = "no partner 2 in row"; return false; }

    if (cnt_2 == 1) {
        if (true_p >= d) { err_msg = "cnt_2 == 1 but true_p >= d"; return false; }
    } else {
        if (true_p <= d) { err_msg = "cnt_2 == 0 but true_p <= d"; return false; }
        if (inst.kind2_partner[d] >= 0) {
            if (inst.kind2_partner[d] != true_p) {
                err_msg = "kind2_partner mismatch"; return false;
            }
        } else {
            if (inst.forbidden_partner[d][true_p]) {
                err_msg = "partner is forbidden"; return false;
            }
            if (partner[true_p] >= 0) {
                err_msg = "partner already partnered"; return false;
            }
            if (inst.kind2_partner[true_p] >= 0) {
                err_msg = "partner is kind2_partner of other"; return false;
            }
            for (int v : inst.edges_of[true_p]) {
                if (cur_block[v] + 2 > target_block[v]) {
                    err_msg = "partner violates block capacity"; return false;
                }
            }
            for (int j = 0; j < d; ++j) {
                if (cur_dot[j] + 2 * Q[j][true_p] > target_dot[j]) {
                    err_msg = "partner violates dot capacity"; return false;
                }
            }
        }
    }

    // 5. Remaining ones and requirements
    int p = (cnt_2 == 1) ? -1 : true_p;
    int rem_ones = (inst.k - 4) - cnt_1;
    std::vector<int> req_block = target_block;
    for (int v = 0; v < inst.m; ++v) {
        req_block[v] -= cur_block[v];
        if (p >= 0 && inst.E[v][p]) req_block[v] -= 2;
        if (req_block[v] < 0) { err_msg = "req_block < 0"; return false; }
    }
    int sum_req_block = 0;
    for (int v = 0; v < inst.m; ++v) sum_req_block += req_block[v];
    if (sum_req_block != 2 * rem_ones) {
        err_msg = "sum_req_block != 2 * rem_ones"; return false;
    }

    std::vector<int> req_dot = target_dot;
    for (int j = 0; j < d; ++j) {
        req_dot[j] -= cur_dot[j];
        if (p >= 0) req_dot[j] -= 2 * Q[j][p];
        if (req_dot[j] < 0) { err_msg = "req_dot < 0"; return false; }
    }

    // 6. Eligible columns
    std::vector<int> eligible_cols;
    std::vector<int> col_to_el_idx(inst.no, -1);
    for (int col = d + 1; col < inst.no; ++col) {
        if (col == p) continue;
        bool ok = true;
        for (int v : inst.edges_of[col]) {
            if (req_block[v] <= 0) { ok = false; break; }
        }
        if (!ok) continue;
        for (int j = 0; j < d; ++j) {
            if (Q[j][col] > 0 && req_dot[j] < Q[j][col]) { ok = false; break; }
        }
        if (!ok) continue;
        col_to_el_idx[col] = (int)eligible_cols.size();
        eligible_cols.push_back(col);
    }

    if ((int)eligible_cols.size() < rem_ones) {
        err_msg = "eligible_cols.size() < rem_ones"; return false;
    }

    std::vector<int> true_ones_cols;
    for (int col = d + 1; col < inst.no; ++col) {
        if (col == p) continue;
        if (row[col] == 1) {
            if (col_to_el_idx[col] < 0) {
                err_msg = "true 1 at col " + std::to_string(col) + " is not in eligible_cols";
                return false;
            }
            true_ones_cols.push_back(col);
        }
    }
    if ((int)true_ones_cols.size() != rem_ones) {
        err_msg = "true_ones_cols.size() != rem_ones"; return false;
    }

    // 7. Suffix capacity tables
    int num_el = eligible_cols.size();
    std::vector<std::vector<int>> rem_block_cap(num_el + 1, std::vector<int>(inst.m, 0));
    std::vector<std::vector<int>> rem_dot_cap(num_el + 1, std::vector<int>(d, 0));
    for (int i = num_el - 1; i >= 0; --i) {
        int c = eligible_cols[i];
        rem_block_cap[i] = rem_block_cap[i + 1];
        for (int v : inst.edges_of[c]) rem_block_cap[i][v]++;
        rem_dot_cap[i] = rem_dot_cap[i + 1];
        for (int j = 0; j < d; ++j) rem_dot_cap[i][j] += Q[j][c];
    }

    for (int v = 0; v < inst.m; ++v) {
        if (req_block[v] > rem_block_cap[0][v]) {
            err_msg = "initial req_block > rem_block_cap[0]"; return false;
        }
    }
    for (int j = 0; j < d; ++j) {
        if (req_dot[j] > rem_dot_cap[0][j]) {
            err_msg = "initial req_dot > rem_dot_cap[0]"; return false;
        }
    }

    // 8. Simulate combination branch trajectory
    std::vector<int> cur_req_block = req_block;
    std::vector<int> cur_req_dot = req_dot;
    int ones_left = rem_ones;
    for (int idx = 0; idx < num_el; ++idx) {
        int col = eligible_cols[idx];
        if (idx + ones_left > num_el) {
            err_msg = "combination prune: idx + ones_left > num_el"; return false;
        }
        for (int v = 0; v < inst.m; ++v) {
            if (cur_req_block[v] > rem_block_cap[idx][v]) {
                err_msg = "combination prune: req_block > rem_block_cap at idx " + std::to_string(idx);
                return false;
            }
        }
        for (int j = 0; j < d; ++j) {
            if (cur_req_dot[j] > rem_dot_cap[idx][j]) {
                err_msg = "combination prune: req_dot > rem_dot_cap at idx " + std::to_string(idx);
                return false;
            }
        }

        bool is_one = (row[col] == 1);
        if (is_one) {
            for (int v : inst.edges_of[col]) {
                if (cur_req_block[v] <= 0) {
                    err_msg = "can_pick false for true 1 at col " + std::to_string(col);
                    return false;
                }
            }
            for (int j = 0; j < d; ++j) {
                if (Q[j][col] > 0 && cur_req_dot[j] < Q[j][col]) {
                    err_msg = "can_pick false (dot) for true 1 at col " + std::to_string(col);
                    return false;
                }
            }
            for (int v : inst.edges_of[col]) cur_req_block[v]--;
            for (int j = 0; j < d; ++j) cur_req_dot[j] -= Q[j][col];
            ones_left--;
        }
    }
    if (ones_left != 0) {
        err_msg = "ones_left != 0 at end of eligible_cols"; return false;
    }

    // 9. Canonicity
    if (!is_canonical(d, row)) {
        err_msg = "row is not canonical under G_r"; return false;
    }

    return true;
}

} // namespace z2_search
