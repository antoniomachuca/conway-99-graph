#include "search_core.h"
#include <iostream>
#include <fstream>
#include <string>
#include <cstring>

using namespace z2_search;

void print_usage(const char* prog) {
    std::cerr << "Usage: " << prog << " [options]\n"
              << "Options:\n"
              << "  --graph-type <type>    Problem type (r02, r18, r19, kdeg3, gamma3, gamma4)\n"
              << "  --mode <mode>          Execution mode: solve, count, probe, check (default: solve)\n"
              << "  --max-depth <depth>    Maximum row depth (default: all rows)\n"
              << "  --timeout <seconds>    Timeout in seconds (default: 1800)\n"
              << "  --samples <num>        Number of random walks in probe mode (default: 100)\n"
              << "  --seed <seed>          Random seed for probe mode (default: 20261101)\n"
              << "  --input-json <path>    Load problem instance from JSON file\n"
              << "  --output-json <path>   Write result JSON to file\n"
              << "  --fixed-prefix <path>  Load fixed prefix matrix from JSON file or string\n"
              << "  --verbose              Verbose logging\n";
}

int main(int argc, char* argv[]) {
    std::string graph_type = "r02";
    std::string mode_str = "solve";
    int max_depth = -1;
    double timeout = 1800.0;
    int samples = 100;
    uint64_t seed = 20261101ULL;
    std::string fixed_prefix_arg = "";
    std::string input_json_path = "";
    std::string output_json_path = "";
    bool verbose = false;

    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--graph-type") == 0 && i + 1 < argc) {
            graph_type = argv[++i];
        } else if (std::strcmp(argv[i], "--mode") == 0 && i + 1 < argc) {
            mode_str = argv[++i];
        } else if (std::strcmp(argv[i], "--max-depth") == 0 && i + 1 < argc) {
            max_depth = std::stoi(argv[++i]);
        } else if (std::strcmp(argv[i], "--timeout") == 0 && i + 1 < argc) {
            timeout = std::stod(argv[++i]);
        } else if (std::strcmp(argv[i], "--samples") == 0 && i + 1 < argc) {
            samples = std::stoi(argv[++i]);
        } else if (std::strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
            seed = std::stoull(argv[++i]);
        } else if (std::strcmp(argv[i], "--input-json") == 0 && i + 1 < argc) {
            input_json_path = argv[++i];
        } else if (std::strcmp(argv[i], "--fixed-prefix") == 0 && i + 1 < argc) {
            fixed_prefix_arg = argv[++i];
        } else if (std::strcmp(argv[i], "--output-json") == 0 && i + 1 < argc) {
            output_json_path = argv[++i];
        } else if (std::strcmp(argv[i], "--verbose") == 0) {
            verbose = true;
        } else if (std::strcmp(argv[i], "--help") == 0 || std::strcmp(argv[i], "-h") == 0) {
            print_usage(argv[0]);
            return 0;
        } else {
            std::cerr << "Unknown option: " << argv[i] << "\n";
            print_usage(argv[0]);
            return 1;
        }
    }

    QuotientInstance inst;
    if (!input_json_path.empty()) {
        try {
            inst = QuotientInstance::load_from_file(input_json_path);
        } catch (const std::exception& e) {
            std::cerr << "Error loading instance: " << e.what() << "\n";
            return 1;
        }
    } else {
        inst = QuotientInstance::create_conway(graph_type);
    }

    if (!fixed_prefix_arg.empty()) {
        std::string content = fixed_prefix_arg;
        if (fixed_prefix_arg[0] != '[') {
            std::ifstream f(fixed_prefix_arg);
            if (f.is_open()) {
                std::string str((std::istreambuf_iterator<char>(f)),
                                 std::istreambuf_iterator<char>());
                content = str;
            }
        }
        size_t fp_pos = content.find("\"fixed_prefix\"");
        size_t start = (fp_pos != std::string::npos) ? content.find("[", fp_pos) : content.find("[");
        if (start != std::string::npos) {
            size_t end = content.rfind("]");
            if (end != std::string::npos && end > start) {
                std::string sub = content.substr(start, end - start + 1);
                std::vector<uint8_t> current_row;
                int current_num = 0;
                bool in_number = false;
                inst.fixed_prefix.clear();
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

    SearchConfig cfg;
    if (mode_str == "solve") {
        cfg.mode = SearchConfig::MODE_SOLVE;
    } else if (mode_str == "count") {
        cfg.mode = SearchConfig::MODE_COUNT;
    } else if (mode_str == "probe") {
        cfg.mode = SearchConfig::MODE_PROBE;
    } else if (mode_str == "check") {
        cfg.mode = SearchConfig::MODE_CHECK;
        if (inst.fixed_prefix.empty()) {
            std::cerr << "Error: check mode requires a fixed prefix\n";
            return 1;
        }
    } else {
        std::cerr << "Invalid mode: " << mode_str << "\n";
        return 1;
    }

    cfg.max_depth = (max_depth > 0) ? std::min(max_depth, inst.no) : inst.no;
    cfg.timeout_seconds = timeout;
    cfg.num_samples = samples;
    cfg.random_seed = seed;
    cfg.verbose = verbose;

    SearchEngine engine(inst, cfg);
    SearchResult res = engine.run();

    std::string json_out = res.to_json();
    std::cout << json_out << "\n";

    if (!output_json_path.empty()) {
        std::ofstream outfile(output_json_path);
        if (outfile.is_open()) {
            outfile << json_out << "\n";
        } else {
            std::cerr << "Warning: could not open " << output_json_path << " for writing\n";
        }
    }

    return 0;
}
