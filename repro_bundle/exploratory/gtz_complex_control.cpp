// Control test: verify our exact LSE + pattern-search optimizer EASILY finds complex GTZ violations
// at complex (2, 4) (true t_C = sqrt(3+sqrt(3)) => ratio = 1.08766)
// and complex (3, 6) (Holden U_1 gives ratio = 1.14412).
#include <Eigen/Dense>
#include <algorithm>
#include <cmath>
#include <complex>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>

using Eigen::MatrixXcd;
using Eigen::VectorXcd;
using cd = std::complex<double>;

static void orthonormalize(MatrixXcd& U) {
    int r = U.cols();
    for (int pass = 0; pass < 2; ++pass) {
        for (int j = 0; j < r; ++j) {
            for (int k = 0; k < j; ++k) {
                cd dot = U.col(k).dot(U.col(j)); // Eigen dot is conjugate-linear in first arg: col(k)^* col(j)
                U.col(j).noalias() -= dot * U.col(k);
            }
            double nrm = U.col(j).norm();
            if (nrm > 1e-15) U.col(j) /= nrm;
        }
    }
}

int main(int argc, char** argv) {
    int r = (argc > 1) ? std::stoi(argv[1]) : 3;
    int n = (argc > 2) ? std::stoi(argv[2]) : 6;
    int trials = (argc > 3) ? std::stoi(argv[3]) : 20;

    std::vector<std::vector<int>> sets;
    std::vector<int> cur(r);
    auto dfs = [&](auto&& self, int idx, int start) -> void {
        if (idx == r) { sets.push_back(cur); return; }
        for (int i = start; i <= n - (r - idx); ++i) { cur[idx] = i; self(self, idx + 1, i + 1); }
    };
    dfs(dfs, 0, 0);

    double global_best = 1e18;
    for (int t = 0; t < trials; ++t) {
        std::mt19937_64 rng(999900 + t);
        std::normal_distribution<double> N01(0.0, 1.0);
        MatrixXcd U(n, r);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < r; ++j)
                U(i, j) = cd(N01(rng), N01(rng));
        orthonormalize(U);

        double best_nb = 1e18;
        MatrixXcd best_U = U;
        struct Stage { double tau; int steps; double lr; };
        std::vector<Stage> stages = {{20.0, 250, 0.04}, {100.0, 300, 0.015}, {500.0, 350, 0.004}, {2500.0, 350, 0.001}};

        for (auto st : stages) {
            MatrixXcd mU = MatrixXcd::Zero(n, r);
            Eigen::MatrixXd vU = Eigen::MatrixXd::Zero(n, r);
            for (int step = 1; step <= st.steps; ++step) {
                int m = sets.size();
                std::vector<double> lams(m);
                std::vector<VectorXcd> vecs(m);
                double max_lam = -1.0;
                MatrixXcd M(r, r);
                for (int idx = 0; idx < m; ++idx) {
                    M.setZero();
                    for (int a = 0; a < r; ++a) {
                        int row = sets[idx][a];
                        M.noalias() += (double)n * (U.row(row).adjoint() * U.row(row));
                    }
                    Eigen::SelfAdjointEigenSolver<MatrixXcd> es(M);
                    lams[idx] = std::max(0.0, es.eigenvalues()(0));
                    vecs[idx] = es.eigenvectors().col(0);
                    if (lams[idx] > max_lam) max_lam = lams[idx];
                }
                if (max_lam < best_nb) { best_nb = max_lam; best_U = U; }
                double sum_e = 0.0;
                for (double l : lams) if ((l - max_lam) * st.tau > -50.0) sum_e += std::exp((l - max_lam) * st.tau);
                MatrixXcd grad = MatrixXcd::Zero(n, r);
                for (int idx = 0; idx < m; ++idx) {
                    double d = (lams[idx] - max_lam) * st.tau;
                    if (d <= -50.0) continue;
                    double p = std::exp(d) / sum_e;
                    const auto& y = vecs[idx];
                    for (int a = 0; a < r; ++a) {
                        int row = sets[idx][a];
                        // d/d(U_row^*) [n |u_row y|^2] = n (u_row y) y^* -> conjugate row gradient
                        cd dot = (U.row(row) * y)(0);
                        grad.row(row).noalias() += (2.0 * p * n) * dot * y.adjoint();
                    }
                }
                grad.noalias() -= U * (U.adjoint() * grad);
                mU = 0.85 * mU + 0.15 * grad;
                vU = 0.995 * vU + 0.005 * grad.cwiseAbs2();
                double c1 = 1.0 - std::pow(0.85, step), c2 = 1.0 - std::pow(0.995, step);
                MatrixXcd sU = (mU / c1).cwiseQuotient(((vU / c2).array().sqrt() + 1e-12).matrix());
                sU.noalias() -= U * (U.adjoint() * sU);
                U.noalias() -= st.lr * sU;
                orthonormalize(U);
            }
            U = best_U;
        }
        if (best_nb < global_best) global_best = best_nb;
    }
    std::cout << std::fixed << std::setprecision(8)
              << "COMPLEX (" << r << "," << n << ") trials=" << trials
              << " -> best n*beta = " << global_best
              << "  ratio f/sqrt(n) = " << (1.0 / std::sqrt(global_best)) << std::endl;
    return 0;
}
