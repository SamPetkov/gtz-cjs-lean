// High-speed Stiefel + Weight-Simplex Minimax Optimizer for GTZ Conjecture (RA-18)
// Supports both UNWEIGHTED (w_i = 1/n) and WEIGHTED (w in simplex) GTZ optimization.
// Uses:
//   1. Exact 3x3 closed-form / Eigen SelfAdjointEigenSolver for min eigenvalue of r x r Gram matrix
//   2. Multi-stage Log-Sum-Exp Riemannian Adam / BB-gradient homotopy on Grassmannian x Simplex
//   3. Exact active-set nonsmooth coordinate/Nelder-Mead/subgradient polish on tangent space
//   4. Strict double-precision verification over ALL C(n, r) subsets.

#include <Eigen/Dense>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <omp.h>
#include <random>
#include <sstream>
#include <string>
#include <vector>

using Eigen::MatrixXd;
using Eigen::VectorXd;

struct SubsetList {
    int n, r;
    std::vector<std::vector<int>> sets;
    void init(int n_, int r_) {
        n = n_;
        r = r_;
        sets.clear();
        std::vector<int> cur(r);
        auto dfs = [&](auto&& self, int idx, int start) -> void {
            if (idx == r) {
                sets.push_back(cur);
                return;
            }
            for (int i = start; i <= n - (r - idx); ++i) {
                cur[idx] = i;
                self(self, idx + 1, i + 1);
            }
        };
        dfs(dfs, 0, 0);
    }
};

// Fast exact polar/QR orthonormalization: returns Q with Q^T Q = I_r
static inline void orthonormalize(MatrixXd& U) {
    // Modified Gram-Schmidt with reorthogonalization (fast and accurate to 1e-15 for small r)
    const int n = U.rows();
    const int r = U.cols();
    for (int pass = 0; pass < 2; ++pass) {
        for (int j = 0; j < r; ++j) {
            for (int k = 0; k < j; ++k) {
                double dot = U.col(k).dot(U.col(j));
                U.col(j).noalias() -= dot * U.col(k);
            }
            double nrm = U.col(j).norm();
            if (nrm > 1e-15) {
                U.col(j) /= nrm;
            }
        }
    }
}

// Fast exact smallest eigenvalue + unit eigenvector of r x r symmetric PSD matrix M
// For r == 2, 3 we use fast closed-form / Eigen::SelfAdjointEigenSolver
static inline double min_eig_vec(const MatrixXd& M, VectorXd& v_out) {
    const int r = M.rows();
    if (r == 2) {
        double a = M(0, 0), b = M(0, 1), d = M(1, 1);
        double tr = a + d;
        double diff = a - d;
        double disc = std::sqrt(diff * diff + 4.0 * b * b);
        double lam = 0.5 * (tr - disc);
        // Eigenvector for lam: (a - lam) x + b y = 0
        double x = -b, y = a - lam;
        double n1 = x * x + y * y;
        double x2 = d - lam, y2 = -b;
        double n2 = x2 * x2 + y2 * y2;
        if (n1 >= n2 && n1 > 1e-30) {
            double inv = 1.0 / std::sqrt(n1);
            v_out(0) = x * inv;
            v_out(1) = y * inv;
        } else if (n2 > 1e-30) {
            double inv = 1.0 / std::sqrt(n2);
            v_out(0) = x2 * inv;
            v_out(1) = y2 * inv;
        } else {
            v_out(0) = 1.0;
            v_out(1) = 0.0;
        }
        return lam;
    }
    if (r == 3) {
        Eigen::Matrix3d M3 = M;
        Eigen::SelfAdjointEigenSolver<Eigen::Matrix3d> es;
        es.computeDirect(M3);
        v_out = es.eigenvectors().col(0);
        return es.eigenvalues()(0);
    }
    Eigen::SelfAdjointEigenSolver<MatrixXd> es(M);
    v_out = es.eigenvectors().col(0);
    return es.eigenvalues()(0);
}

struct EvalResult {
    double beta;        // max_{|I|=r} lambda_min(M_I)
    int best_idx;       // argmax index
    int active_count;   // number within 1e-4 of beta
    double lse_val;
};

// Evaluate beta and optionally LSE gradient wrt U (Grassmannian) and s (softmax logits of w)
// In weighted mode: M_I = sum_{i in I} (u_i u_i^T) / w_i, target >= 1.0 (counterexample < 1.0)
// In unweighted mode: w_i = 1/n, same formula! Then beta = n * beta_unweighted, target >= 1.0!
static EvalResult eval_and_grad(
    const MatrixXd& U,
    const VectorXd& w,
    const SubsetList& subs,
    double tau,
    bool need_grad,
    bool opt_weights,
    MatrixXd& gradU,
    VectorXd& gradS,
    std::vector<double>& lams_buf,
    std::vector<VectorXd>& vecs_buf
) {
    const int n = U.rows();
    const int r = U.cols();
    const int m = (int)subs.sets.size();
    if ((int)lams_buf.size() != m) {
        lams_buf.resize(m);
        vecs_buf.assign(m, VectorXd::Zero(r));
    }

    MatrixXd M(r, r);
    VectorXd v(r);
    double max_lam = -1.0;
    int best_idx = 0;

    for (int idx = 0; idx < m; ++idx) {
        M.setZero();
        const auto& I = subs.sets[idx];
        for (int t = 0; t < r; ++t) {
            int row = I[t];
            double invw = 1.0 / w(row);
            for (int a = 0; a < r; ++a) {
                double ua = U(row, a) * invw;
                for (int b = a; b < r; ++b) {
                    M(a, b) += ua * U(row, b);
                }
            }
        }
        for (int a = 0; a < r; ++a)
            for (int b = 0; b < a; ++b)
                M(a, b) = M(b, a);

        double lam = min_eig_vec(M, v);
        if (lam < 0.0) lam = 0.0;
        lams_buf[idx] = lam;
        vecs_buf[idx] = v;
        if (lam > max_lam) {
            max_lam = lam;
            best_idx = idx;
        }
    }

    int active_cnt = 0;
    double sum_exp = 0.0;
    for (int idx = 0; idx < m; ++idx) {
        double diff = lams_buf[idx] - max_lam;
        if (diff > -1e-4) active_cnt++;
        if (diff * tau > -50.0) {
            sum_exp += std::exp(tau * diff);
        }
    }
    double lse = max_lam + std::log(sum_exp) / tau;

    if (need_grad) {
        gradU.setZero(n, r);
        if (opt_weights) gradS.setZero(n);

        for (int idx = 0; idx < m; ++idx) {
            double diff = lams_buf[idx] - max_lam;
            if (diff * tau <= -50.0) continue;
            double prob = std::exp(tau * diff) / sum_exp;
            const auto& I = subs.sets[idx];
            const VectorXd& y = vecs_buf[idx];
            double lam = lams_buf[idx];
            if (opt_weights) {
                gradS.noalias() += (prob * lam) * w;
            }
            for (int t = 0; t < r; ++t) {
                int row = I[t];
                double dot = 0.0;
                for (int c = 0; c < r; ++c) dot += U(row, c) * y(c);
                double invw = 1.0 / w(row);
                double coeff = prob * (2.0 * dot * invw);
                for (int c = 0; c < r; ++c) gradU(row, c) += coeff * y(c);
                if (opt_weights) {
                    gradS(row) -= prob * (dot * dot * invw);
                }
            }
        }
        // Project onto Grassmannian tangent space: (I - U U^T) gradU
        MatrixXd UtG = U.transpose() * gradU;
        gradU.noalias() -= U * UtG;
    }

    return {max_lam, best_idx, active_cnt, lse};
}

static inline VectorXd softmax_w(const VectorXd& s) {
    double smax = s.maxCoeff();
    VectorXd ex = (s.array() - smax).exp();
    return ex / ex.sum();
}

// Compute exact beta directly with standard Eigen SVD (completely independent check!)
static double independent_verify_beta(const MatrixXd& U, const VectorXd& w, const SubsetList& subs) {
    const int r = U.cols();
    MatrixXd A(r, r);
    double max_smin2 = 0.0;
    for (const auto& I : subs.sets) {
        for (int t = 0; t < r; ++t) {
            double scale = 1.0 / std::sqrt(w(I[t]));
            A.row(t) = U.row(I[t]) * scale;
        }
        Eigen::JacobiSVD<MatrixXd> svd(A);
        double smin = svd.singularValues()(r - 1);
        double smin2 = smin * smin;
        if (smin2 > max_smin2) max_smin2 = smin2;
    }
    return max_smin2;
}

struct TrialOutput {
    double best_beta;
    int active_count;
    MatrixXd best_U;
    VectorXd best_w;
    std::string init_type;
};

static TrialOutput run_single_trial(
    const SubsetList& subs,
    bool weighted,
    uint64_t seed,
    int init_mode,
    int n_steps_scale
) {
    const int n = subs.n;
    const int r = subs.r;
    std::mt19937_64 rng(seed);
    std::normal_distribution<double> N01(0.0, 1.0);
    std::uniform_real_distribution<double> U01(0.0, 1.0);

    MatrixXd U(n, r);
    VectorXd s = VectorXd::Zero(n);
    std::string init_name;

    if (init_mode == 0) {
        // Haar random Stiefel + uniform weights
        init_name = "haar_unif";
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < r; ++j) U(i, j) = N01(rng);
        orthonormalize(U);
        if (weighted) {
            for (int i = 0; i < n; ++i) s(i) = 0.5 * N01(rng);
        }
    } else if (init_mode == 1) {
        // Perturbed (r+1)-block simplex extremizer (Holden Prop 8.1)
        init_name = "perturbed_simplex";
        std::vector<int> m_blk(r + 1, 1);
        int rem = n - (r + 1);
        for (int k = 0; k < rem; ++k) m_blk[rng() % (r + 1)]++;
        VectorXd z(r + 1);
        for (int i = 0; i <= r; ++i) z(i) = std::sqrt((1.0 - (double)m_blk[i] / n) / r);
        // Orthonormal basis of z^\perp
        MatrixXd B = MatrixXd::Random(r + 1, r);
        for (int i = 0; i <= r; ++i)
            for (int j = 0; j < r; ++j) B(i, j) = N01(rng);
        for (int j = 0; j < r; ++j) B.col(j) -= z.dot(B.col(j)) * z;
        orthonormalize(B);
        int row = 0;
        double noise = std::pow(10.0, -0.5 - 2.0 * U01(rng));
        for (int i = 0; i <= r; ++i) {
            double sc = 1.0 / std::sqrt((double)m_blk[i]);
            for (int c = 0; c < m_blk[i]; ++c) {
                for (int j = 0; j < r; ++j)
                    U(row, j) = B(i, j) * sc + noise * N01(rng);
                row++;
            }
        }
        orthonormalize(U);
        if (weighted) {
            for (int i = 0; i < n; ++i) s(i) = 1.5 * N01(rng);
        }
    } else if (init_mode == 2) {
        // Haar + heavily unbalanced log-uniform weights (for weighted mode) or nearly equal-norm rows
        init_name = weighted ? "haar_unbal_w" : "equal_norm_seed";
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < r; ++j) U(i, j) = N01(rng);
        // Sinkhorn-like projection toward equal row norms (tight frame)
        for (int it = 0; it < 20; ++it) {
            orthonormalize(U);
            for (int i = 0; i < n; ++i) {
                double rn = U.row(i).norm();
                if (rn > 1e-12) U.row(i) *= std::sqrt((double)r / n) / rn;
            }
        }
        orthonormalize(U);
        if (weighted) {
            for (int i = 0; i < n; ++i) s(i) = -4.0 * U01(rng);
        }
    } else {
        // Special structured seed: icosahedral ETF for (3,6), or perturbed block-direct-sum
        init_name = "structured_seed";
        if (r == 3 && n == 6) {
            double phi = 0.5 * (1.0 + std::sqrt(5.0));
            MatrixXd V(6, 3);
            V << 0, 1, phi,
                 0, 1, -phi,
                 1, phi, 0,
                 1, -phi, 0,
                 phi, 0, 1,
                -phi, 0, 1;
            orthonormalize(V);
            double noise = 0.15 * U01(rng);
            for (int i = 0; i < 6; ++i)
                for (int j = 0; j < 3; ++j) V(i, j) += noise * N01(rng);
            orthonormalize(V);
            U = V;
        } else {
            // Two-group or Grassmannian random with small rank-1 spikes
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < r; ++j) U(i, j) = N01(rng);
            orthonormalize(U);
            // Make rows have heterogeneous norms before re-orthonormalizing
            for (int i = 0; i < n; ++i) U.row(i) *= std::exp(1.0 * N01(rng));
            orthonormalize(U);
        }
        if (weighted) {
            for (int i = 0; i < n; ++i) s(i) = 2.0 * N01(rng);
        }
    }

    VectorXd w = weighted ? softmax_w(s) : VectorXd::Constant(n, 1.0 / n);

    MatrixXd gradU(n, r), mU = MatrixXd::Zero(n, r), vU = MatrixXd::Zero(n, r);
    VectorXd gradS(n), mS = VectorXd::Zero(n), vS = VectorXd::Zero(n);
    std::vector<double> lams_buf;
    std::vector<VectorXd> vecs_buf;

    double best_beta = 1e18;
    int best_active = 0;
    MatrixXd best_U = U;
    VectorXd best_w = w;

    // Multi-stage LSE homotopy with Riemannian Adam + cosine decay
    struct Stage { double tau; int steps; double lrU; double lrS; };
    std::vector<Stage> stages = {
        {15.0,    250 * n_steps_scale, 0.04,  0.08},
        {60.0,    300 * n_steps_scale, 0.015, 0.03},
        {250.0,   350 * n_steps_scale, 0.005, 0.01},
        {1000.0,  400 * n_steps_scale, 0.0015, 0.003},
        {5000.0,  400 * n_steps_scale, 0.0004, 0.0008},
        {25000.0, 300 * n_steps_scale, 0.0001, 0.0002}
    };

    const double b1 = 0.85, b2 = 0.995, eps = 1e-12;
    for (const auto& st : stages) {
        mU.setZero(); vU.setZero();
        mS.setZero(); vS.setZero();
        for (int t = 1; t <= st.steps; ++t) {
            auto res = eval_and_grad(U, w, subs, st.tau, true, weighted, gradU, gradS, lams_buf, vecs_buf);
            if (res.beta < best_beta) {
                best_beta = res.beta;
                best_active = res.active_count;
                best_U = U;
                best_w = w;
            }
            double decay = 0.5 * (1.0 + std::cos(3.141592653589793 * (t - 1) / st.steps));
            double lrU = st.lrU * (0.1 + 0.9 * decay);
            double lrS = st.lrS * (0.1 + 0.9 * decay);

            mU = b1 * mU + (1.0 - b1) * gradU;
            vU = b2 * vU + (1.0 - b2) * gradU.cwiseProduct(gradU);
            double c1 = 1.0 - std::pow(b1, t);
            double c2 = 1.0 - std::pow(b2, t);
            MatrixXd stepU = (mU / c1).cwiseQuotient(((vU / c2).array().sqrt() + eps).matrix());
            // Project step onto tangent space
            stepU.noalias() -= U * (U.transpose() * stepU);
            U.noalias() -= lrU * stepU;
            orthonormalize(U);

            if (weighted) {
                mS = b1 * mS + (1.0 - b1) * gradS;
                vS = b2 * vS + (1.0 - b2) * gradS.cwiseProduct(gradS);
                VectorXd stepS = (mS / c1).cwiseQuotient(((vS / c2).array().sqrt() + eps).matrix());
                s.noalias() -= lrS * stepS;
                // Center and clamp s to prevent numerical underflow (w_i >= ~1e-6)
                double smean = s.mean();
                s.array() -= smean;
                s = s.array().max(-12.0).min(12.0);
                w = softmax_w(s);
            }
        }
        // Reset to best point between stages
        U = best_U;
        w = best_w;
        if (weighted) {
            s = w.array().log();
            s.array() -= s.mean();
        }
    }

    // Nonsmooth direct pattern-search / random-direction minimax polish around best_U, best_w
    U = best_U;
    w = best_w;
    if (weighted) {
        s = w.array().log();
        s.array() -= s.mean();
    }
    double rad = 1e-2;
    for (int it = 0; it < 400 * n_steps_scale; ++it) {
        MatrixXd dU(n, r);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < r; ++j) dU(i, j) = N01(rng);
        dU.noalias() -= U * (U.transpose() * dU);
        double dn = dU.norm();
        if (dn > 1e-15) dU /= dn;

        MatrixXd U_try = U + rad * dU;
        orthonormalize(U_try);
        VectorXd s_try = s;
        VectorXd w_try = w;
        if (weighted) {
            VectorXd ds(n);
            for (int i = 0; i < n; ++i) ds(i) = N01(rng);
            ds.array() -= ds.mean();
            double dsn = ds.norm();
            if (dsn > 1e-15) ds /= dsn;
            s_try = (s + rad * ds).array().max(-14.0).min(14.0);
            w_try = softmax_w(s_try);
        }
        auto res = eval_and_grad(U_try, w_try, subs, 1e5, false, false, gradU, gradS, lams_buf, vecs_buf);
        if (res.beta < best_beta) {
            best_beta = res.beta;
            best_active = res.active_count;
            best_U = U_try;
            best_w = w_try;
            U = U_try;
            w = w_try;
            s = s_try;
            rad *= 1.15;
            if (rad > 0.05) rad = 0.05;
        } else {
            rad *= 0.985;
            if (rad < 1e-10) rad = 1e-3;
        }
    }

    return {best_beta, best_active, best_U, best_w, init_name};
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "Usage: " << argv[0] << " <r> <n> <weighted:0|1> <trials> [steps_scale=1] [out_prefix]\n";
        return 1;
    }
    int r = std::stoi(argv[1]);
    int n = std::stoi(argv[2]);
    bool weighted = std::stoi(argv[3]) != 0;
    int trials = std::stoi(argv[4]);
    int steps_scale = (argc >= 6) ? std::stoi(argv[5]) : 1;
    std::string out_prefix = (argc >= 7) ? argv[6] : "";

    // Enforce strict max 5 threads
    int max_t = std::min(5, omp_get_max_threads());
    omp_set_num_threads(max_t);

    SubsetList subs;
    subs.init(n, r);

    auto t0 = std::chrono::steady_clock::now();
    std::cout << "=== GTZ Optimizer: (r=" << r << ", n=" << n << ") mode="
              << (weighted ? "WEIGHTED" : "UNWEIGHTED")
              << " C(n,r)=" << subs.sets.size()
              << " trials=" << trials << " threads=" << max_t << " ===" << std::endl;

    std::vector<TrialOutput> results(trials);
    #pragma omp parallel for schedule(dynamic)
    for (int t = 0; t < trials; ++t) {
        uint64_t seed = 202612140000ULL + (uint64_t)r * 1000000ULL + (uint64_t)n * 10000ULL + (uint64_t)(weighted ? 5000 : 0) + (uint64_t)t;
        int init_mode = t % 4;
        results[t] = run_single_trial(subs, weighted, seed, init_mode, steps_scale);
    }

    // Sort by best_beta ascending (smallest beta = largest f(U)/sqrt(n)!)
    std::sort(results.begin(), results.end(), [](const TrialOutput& a, const TrialOutput& b) {
        return a.best_beta < b.best_beta;
    });

    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();

    const auto& best = results[0];
    double svd_beta = independent_verify_beta(best.best_U, best.best_w, subs);
    double orth_err = (best.best_U.transpose() * best.best_U - MatrixXd::Identity(r, r)).norm();
    double w_sum = best.best_w.sum();
    double ratio = 1.0 / std::sqrt(svd_beta); // f(U)/sqrt(n) for unweighted, or weighted ratio (> 1 means COUNTEREXAMPLE!)

    std::cout << std::fixed << std::setprecision(12);
    std::cout << "Elapsed: " << std::setprecision(2) << elapsed << "s\n";
    std::cout << std::setprecision(12);
    std::cout << "BEST normalized beta (= n*beta_unw or beta_wt): " << best.best_beta
              << " (SVD verified: " << svd_beta << ")\n";
    std::cout << "BEST ratio (= f(U)/sqrt(n) or f_wt):           " << ratio
              << "  (f(U) = " << ratio * std::sqrt((double)n) << ", sqrt(n) = " << std::sqrt((double)n) << ")\n";
    std::cout << "Orthonormality err: " << std::scientific << orth_err
              << "  sum(w)=" << std::fixed << std::setprecision(12) << w_sum
              << "  active_subsets=" << best.active_count
              << "  init=" << best.init_type << "\n";

    // Print top 5 trials
    std::cout << "Top 5 trials (norm_beta | ratio | init):\n";
    for (int k = 0; k < std::min(5, trials); ++k) {
        std::cout << "  #" << k << ": beta=" << results[k].best_beta
                  << "  ratio=" << (1.0 / std::sqrt(results[k].best_beta))
                  << "  active=" << results[k].active_count
                  << "  (" << results[k].init_type << ")\n";
    }

    if (svd_beta < 1.0 - 1e-6) {
        std::cout << "!!! POTENTIAL COUNTEREXAMPLE DETECTED: svd_beta = " << svd_beta
                  << " < 1.0 (ratio = " << ratio << ") !!!\n";
    }

    if (!out_prefix.empty()) {
        std::ofstream fout(out_prefix + "_best.txt");
        fout << std::setprecision(17);
        fout << "# r=" << r << " n=" << n << " weighted=" << weighted << "\n";
        fout << "# svd_beta=" << svd_beta << " ratio=" << ratio << " orth_err=" << orth_err << "\n";
        fout << "WEIGHTS\n";
        for (int i = 0; i < n; ++i) fout << best.best_w(i) << (i + 1 < n ? " " : "\n");
        fout << "U_MATRIX\n";
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < r; ++j)
                fout << best.best_U(i, j) << (j + 1 < r ? " " : "\n");
        }
        fout << "ROW_NORMS_SQ\n";
        for (int i = 0; i < n; ++i) fout << best.best_U.row(i).squaredNorm() << (i + 1 < n ? " " : "\n");
    }

    return 0;
}
