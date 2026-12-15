#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

struct Clause {
    int len;
    int v[3];
};

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage: flag_search <instance.txt> <out.txt> <seconds> [seed]\n";
        return 1;
    }
    std::string in_path = argv[1];
    std::string out_path = argv[2];
    double max_sec = std::stod(argv[3]);
    uint64_t seed = (argc >= 5) ? std::stoull(argv[4]) : 42ULL;

    std::ifstream fin(in_path);
    if (!fin) { std::cerr << "Cannot open " << in_path << "\n"; return 1; }
    int N, M;
    double scale;
    fin >> N >> M >> scale;
    std::vector<int64_t> w(N);
    for (int i = 0; i < N; ++i) fin >> w[i];

    std::vector<Clause> clauses(M);
    std::vector<std::vector<int>> v2c(N);
    for (int c = 0; c < M; ++c) {
        fin >> clauses[c].len;
        for (int j = 0; j < clauses[c].len; ++j) {
            fin >> clauses[c].v[j];
            v2c[clauses[c].v[j]].push_back(c);
        }
    }

    // Build order sorted by weight descending
    std::vector<int> by_wt(N);
    std::iota(by_wt.begin(), by_wt.end(), 0);
    std::sort(by_wt.begin(), by_wt.end(), [&](int a, int b) { return w[a] > w[b]; });

    std::mt19937_64 rng(seed);
    std::vector<uint8_t> in(N, 0), best_in(N, 0);
    std::vector<uint8_t> ccnt(M, 0);
    int64_t cur_mass = 0, best_mass = 0;

    auto add_var = [&](int u) {
        in[u] = 1;
        cur_mass += w[u];
        for (int c : v2c[u]) ccnt[c]++;
    };
    auto rem_var = [&](int u) {
        in[u] = 0;
        cur_mass -= w[u];
        for (int c : v2c[u]) ccnt[c]--;
    };
    auto can_add = [&](int u) -> bool {
        if (in[u]) return false;
        for (int c : v2c[u]) {
            if (ccnt[c] + 1 >= clauses[c].len) return false;
        }
        return true;
    };

    // Fast greedy fill (optionally shuffled among ties or slightly perturbed)
    std::vector<int> order(N);
    auto greedy_fill = [&](bool randomize) {
        if (!randomize) {
            for (int u : by_wt) {
                if (can_add(u)) add_var(u);
            }
        } else {
            // Greedy by w[u] * uniform(0.85, 1.15)
            std::vector<std::pair<double, int>> scored;
            scored.reserve(N);
            std::uniform_real_distribution<double> U(0.75, 1.25);
            for (int u = 0; u < N; ++u) {
                if (!in[u] && can_add(u)) {
                    scored.push_back({(double)w[u] * U(rng), u});
                }
            }
            std::sort(scored.begin(), scored.end(), [](const auto& a, const auto& b) { return a.first > b.first; });
            for (const auto& [_, u] : scored) {
                if (can_add(u)) add_var(u);
            }
        }
    };

    // Verify feasibility helper
    auto verify_sol = [&](const std::vector<uint8_t>& sol) -> int64_t {
        int64_t tot = 0;
        for (int i = 0; i < N; ++i) if (sol[i]) tot += w[i];
        for (int c = 0; c < M; ++c) {
            int s = 0;
            for (int j = 0; j < clauses[c].len; ++j) s += sol[clauses[c].v[j]];
            if (s >= clauses[c].len) return -1;
        }
        return tot;
    };

    auto t_start = std::chrono::steady_clock::now();
    auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    };

    // Multi-start Iterated Local Search (ILS) with Tabu Ejection-Chain + Greedy Repair!
    std::vector<int> tabu(N, 0);
    std::vector<int> eject;
    std::vector<int> mark_stamp(N, 0);
    int stamp = 1;
    int iter = 0;
    int restarts = 0;

    // Candidate list of nonzero-weight variables
    std::vector<int> nonzero;
    for (int i = 0; i < N; ++i) if (w[i] > 0) nonzero.push_back(i);

    while (elapsed() < max_sec) {
        restarts++;
        std::fill(in.begin(), in.end(), 0);
        std::fill(ccnt.begin(), ccnt.end(), 0);
        std::fill(tabu.begin(), tabu.end(), 0);
        cur_mass = 0;

        if (restarts == 1) {
            greedy_fill(false);
        } else if (restarts % 3 == 0 && best_mass > 0) {
            // Perturb best solution: keep 65%-85% of best_in
            std::uniform_real_distribution<double> U(0.0, 1.0);
            double drop_p = 0.15 + 0.25 * U(rng);
            for (int i = 0; i < N; ++i) {
                if (best_in[i] && U(rng) > drop_p) add_var(i);
            }
            greedy_fill(true);
        } else {
            greedy_fill(true);
        }

        if (cur_mass > best_mass) {
            best_mass = cur_mass;
            best_in = in;
            std::printf("  [t=%.2fs r=%d] NEW BEST mass=%lld eta=%.12f |E|=%d\n",
                        elapsed(), restarts, (long long)best_mass, (double)best_mass * scale,
                        (int)std::accumulate(best_in.begin(), best_in.end(), 0));
            std::fflush(stdout);
        }

        int no_improve = 0;
        int max_no_improve = 4000;
        std::uniform_int_distribution<int> pick_nz(0, (int)nonzero.size() - 1);
        std::uniform_real_distribution<double> U01(0.0, 1.0);
        double T0 = (double)w[by_wt[0]] * 0.12;
        double Tmin = (double)w[by_wt[0]] * 0.0005;

        for (int step = 0; step < 30000 && no_improve < max_no_improve; ++step) {
            if ((step & 1023) == 0 && elapsed() >= max_sec) break;
            iter++;
            double frac = std::min(1.0, (double)step / 25000.0);
            double temp = T0 * std::pow(Tmin / T0, frac);

            // Pick a best/good variable u currently out of the set to force IN, ejecting minimum-weight conflicts!
            int best_u = -1;
            int64_t best_delta = -(1LL << 60);
            int samples = 28;

            for (int s = 0; s < samples; ++s) {
                int u = nonzero[pick_nz(rng)];
                if (in[u]) continue;
                bool is_tabu = (tabu[u] > iter);

                // Compute minimal-weight ejection set for forcing u IN:
                stamp++;
                eject.clear();
                int64_t loss = 0;
                for (int c : v2c[u]) {
                    const Clause& cl = clauses[c];
                    if (ccnt[c] + 1 < cl.len) continue;
                    if (cl.len == 2) {
                        int other = (cl.v[0] == u) ? cl.v[1] : cl.v[0];
                        if (mark_stamp[other] != stamp) {
                            mark_stamp[other] = stamp;
                            eject.push_back(other);
                            loss += w[other];
                        }
                    } else { // len == 3: both other vars are currently IN!
                        int o1 = -1, o2 = -1;
                        for (int j = 0; j < 3; ++j) {
                            if (cl.v[j] != u) {
                                if (o1 == -1) o1 = cl.v[j]; else o2 = cl.v[j];
                            }
                        }
                        // If one is already marked for ejection, clause is already resolved!
                        if (mark_stamp[o1] == stamp || mark_stamp[o2] == stamp) continue;
                        // Pick the cheaper one (with slight random tie-break)
                        int pick = (w[o1] < w[o2]) ? o1 : ((w[o2] < w[o1]) ? o2 : ((rng() & 1) ? o1 : o2));
                        mark_stamp[pick] = stamp;
                        eject.push_back(pick);
                        loss += w[pick];
                    }
                }
                int64_t delta = w[u] - loss;
                if (is_tabu && cur_mass + delta <= best_mass) continue;
                if (delta > best_delta) {
                    best_delta = delta;
                    best_u = u;
                }
            }

            if (best_u == -1) continue;

            // Accept if improving or SA criterion
            if (best_delta >= 0 || U01(rng) < std::exp((double)best_delta / std::max(1.0, temp))) {
                int u = best_u;
                // Recompute exact eject list for u and apply!
                stamp++;
                eject.clear();
                for (int c : v2c[u]) {
                    const Clause& cl = clauses[c];
                    if (ccnt[c] + 1 < cl.len) continue;
                    if (cl.len == 2) {
                        int other = (cl.v[0] == u) ? cl.v[1] : cl.v[0];
                        if (mark_stamp[other] != stamp) {
                            mark_stamp[other] = stamp;
                            eject.push_back(other);
                        }
                    } else {
                        int o1 = -1, o2 = -1;
                        for (int j = 0; j < 3; ++j) {
                            if (cl.v[j] != u) {
                                if (o1 == -1) o1 = cl.v[j]; else o2 = cl.v[j];
                            }
                        }
                        if (mark_stamp[o1] == stamp || mark_stamp[o2] == stamp) continue;
                        int pick = (w[o1] < w[o2]) ? o1 : o2;
                        mark_stamp[pick] = stamp;
                        eject.push_back(pick);
                    }
                }
                for (int e : eject) {
                    rem_var(e);
                    tabu[e] = iter + 7 + (int)(rng() % 11);
                }
                add_var(u);

                // Greedy repair: check neighbors of ejected variables that can now be added!
                for (int e : eject) {
                    for (int c : v2c[e]) {
                        const Clause& cl = clauses[c];
                        for (int j = 0; j < cl.len; ++j) {
                            int cand = cl.v[j];
                            if (!in[cand] && w[cand] > 0 && can_add(cand)) {
                                add_var(cand);
                            }
                        }
                    }
                }

                if (cur_mass > best_mass) {
                    best_mass = cur_mass;
                    best_in = in;
                    no_improve = 0;
                    std::printf("  [t=%.2fs r=%d step=%d] NEW BEST mass=%lld eta=%.12f |E|=%d\n",
                                elapsed(), restarts, step, (long long)best_mass, (double)best_mass * scale,
                                (int)std::accumulate(best_in.begin(), best_in.end(), 0));
                    std::fflush(stdout);
                } else {
                    no_improve++;
                }
            } else {
                no_improve++;
            }
        }
    }

    int64_t chk = verify_sol(best_in);
    if (chk != best_mass) {
        std::cerr << "INTERNAL VERIFY FAIL: chk=" << chk << " best=" << best_mass << "\n";
        return 2;
    }
    std::ofstream fout(out_path);
    fout << best_mass << "\n";
    for (int i = 0; i < N; ++i) if (best_in[i]) fout << i << "\n";
    std::printf("DONE: verified mass=%lld eta=%.12f |E|=%d restarts=%d\n",
                (long long)best_mass, (double)best_mass * scale,
                (int)std::accumulate(best_in.begin(), best_in.end(), 0), restarts);
    return 0;
}
