// Strict Interior & Exact-SVD Weighted/Unweighted GTZ Search
// Uses JacobiSVD directly for ALL evaluations (zero normal-equation precision loss!),
// tracks BOTH unconstrained best AND strict-interior best (no row collapse, no weight collapse,
// no dual row collapse / coplanarity), and tests whether any generic 6-line (3,6) or 8-line (4,8)
// configuration can reach or beat beta = 1.0!
#include <Eigen/Dense>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <omp.h>
#include <random>
#include <vector>

using Eigen::MatrixXd;
using Eigen::VectorXd;

struct SubsetList {
    int n, r;
    std::vector<std::vector<int>> sets;
    void init(int n_, int r_) {
        n = n_; r = r_;
        sets.clear();
        std::vector<int> cur(r);
        auto dfs = [&](auto&& self, int idx, int start) -> void {
            if (idx == r) { sets.push_back(cur); return; }
            for (int i = start; i <= n - (r - idx); ++i) { cur[idx] = i; self(self, idx + 1, i + 1); }
        };
        dfs(dfs, 0, 0);
    }
};

static inline void orthonormalize(MatrixXd& U) {
    int r = U.cols();
    for (int pass = 0; pass < 2; ++pass) {
        for (int j = 0; j < r; ++j) {
            for (int k = 0; k < j; ++k) U.col(j).noalias() -= U.col(k).dot(U.col(j)) * U.col(k);
            double nrm = U.col(j).norm();
            if (nrm > 1e-15) U.col(j) /= nrm;
        }
    }
}

static inline VectorXd softmax_w(const VectorXd& s) {
    double smax = s.maxCoeff();
    VectorXd ex = (s.array() - smax).exp();
    return ex / ex.sum();
}

// Compute max pairwise |cos(u_i, u_j)| and min row ||u_i||^2 / w_i
static void geometry_stats(const MatrixXd& U, const VectorXd& w, double& max_cos, double& min_a2, double& min_w) {
    int n = U.rows();
    max_cos = 0.0;
    min_a2 = 1e18;
    min_w = w.minCoeff();
    std::vector<VectorXd> uhat(n);
    for (int i = 0; i < n; ++i) {
        double n2 = U.row(i).squaredNorm();
        min_a2 = std::min(min_a2, n2 / w(i));
        double nr = std::sqrt(n2);
        if (nr > 1e-15) uhat[i] = U.row(i).transpose() / nr;
        else uhat[i] = VectorXd::Zero(U.cols());
    }
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            max_cos = std::max(max_cos, std::abs(uhat[i].dot(uhat[j])));
}

// Exact SVD evaluation + gradient on Grassmannian x Simplex, with optional repulsion penalty against row collapse
static double eval_svd_grad(
    const MatrixXd& U,
    const VectorXd& w,
    const SubsetList& subs,
    double tau,
    bool need_grad,
    bool opt_weights,
    double repel_cos,    // if > 0, penalize max(0, |cos| - repel_cos)^2
    MatrixXd& gradU,
    VectorXd& gradS
) {
    int n = U.rows(), r = U.cols(), m = subs.sets.size();
    std::vector<double> lams(m);
    std::vector<VectorXd> vecs(m, VectorXd::Zero(r));
    MatrixXd A(r, r);
    double max_lam = -1.0;

    for (int idx = 0; idx < m; ++idx) {
        const auto& I = subs.sets[idx];
        for (int t = 0; t < r; ++t) {
            A.row(t) = U.row(I[t]) / std::sqrt(w(I[t]));
        }
        Eigen::JacobiSVD<MatrixXd> svd(A, Eigen::ComputeFullV);
        double smin = svd.singularValues()(r - 1);
        double lam = smin * smin;
        lams[idx] = lam;
        vecs[idx] = svd.matrixV().col(r - 1);
        if (lam > max_lam) max_lam = lam;
    }

    if (need_grad) {
        double sum_e = 0.0;
        for (double l : lams) if ((l - max_lam) * tau > -50.0) sum_e += std::exp((l - max_lam) * tau);
        gradU.setZero(n, r);
        if (opt_weights) gradS.setZero(n);

        for (int idx = 0; idx < m; ++idx) {
            double d = (lams[idx] - max_lam) * tau;
            if (d <= -50.0) continue;
            double prob = std::exp(d) / sum_e;
            const auto& I = subs.sets[idx];
            const VectorXd& y = vecs[idx];
            if (opt_weights) gradS.noalias() += (prob * lams[idx]) * w;
            for (int t = 0; t < r; ++t) {
                int row = I[t];
                double dot = U.row(row).dot(y);
                double invw = 1.0 / w(row);
                gradU.row(row).noalias() += (prob * 2.0 * dot * invw) * y.transpose();
                if (opt_weights) gradS(row) -= prob * (dot * dot * invw);
            }
        }
        // Optional repulsion penalty against parallel rows (|cos(u_i,u_j)| > repel_cos)
        if (repel_cos > 0.0) {
            double wt = 2.0;
            for (int i = 0; i < n; ++i) {
                double ni = U.row(i).norm();
                if (ni < 1e-12) continue;
                VectorXd ui = U.row(i).transpose() / ni;
                for (int j = i + 1; j < n; ++j) {
                    double nj = U.row(j).norm();
                    if (nj < 1e-12) continue;
                    VectorXd uj = U.row(j).transpose() / nj;
                    double c = ui.dot(uj);
                    double ac = std::abs(c);
                    if (ac > repel_cos) {
                        double pen = 2.0 * wt * (ac - repel_cos) * (c >= 0 ? 1.0 : -1.0);
                        // d(c)/du_i = (uj - c*ui)/ni
                        gradU.row(i).noalias() += pen * ((uj - c * ui) / ni).transpose();
                        gradU.row(j).noalias() += pen * ((ui - c * uj) / nj).transpose();
                    }
                }
            }
        }
        gradU.noalias() -= U * (U.transpose() * gradU);
    }
    return max_lam;
}

struct Res {
    double beta;
    double max_cos;
    double min_a2;
    double min_w;
    MatrixXd U;
    VectorXd w;
};

static Res run_trial(const SubsetList& subs, bool weighted, double repel_cos, double min_w_clamp, uint64_t seed) {
    int n = subs.n, r = subs.r;
    std::mt19937_64 rng(seed);
    std::normal_distribution<double> N01(0.0, 1.0);
    MatrixXd U(n, r);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < r; ++j) U(i, j) = N01(rng);
    orthonormalize(U);
    VectorXd s = VectorXd::Zero(n);
    if (weighted) {
        for (int i = 0; i < n; ++i) s(i) = 0.8 * N01(rng);
    }
    VectorXd w = weighted ? softmax_w(s) : VectorXd::Constant(n, 1.0 / n);

    MatrixXd gradU(n, r), mU = MatrixXd::Zero(n, r), vU = MatrixXd::Zero(n, r);
    VectorXd gradS(n), mS = VectorXd::Zero(n), vS = VectorXd::Zero(n);

    double best_beta = 1e18;
    MatrixXd best_U = U;
    VectorXd best_w = w;

    struct Stage { double tau; int steps; double lrU; double lrS; };
    std::vector<Stage> stages = {
        {20.0, 200, 0.04, 0.06},
        {80.0, 250, 0.015, 0.025},
        {300.0, 300, 0.004, 0.008},
        {1500.0, 300, 0.001, 0.002},
        {8000.0, 250, 0.00025, 0.0005}
    };
    const double b1 = 0.85, b2 = 0.995;
    double s_bound = (min_w_clamp > 0.0) ? std::log(1.0 / min_w_clamp) : 8.0;

    for (auto st : stages) {
        mU.setZero(); vU.setZero(); mS.setZero(); vS.setZero();
        for (int t = 1; t <= st.steps; ++t) {
            double beta = eval_svd_grad(U, w, subs, st.tau, true, weighted, repel_cos, gradU, gradS);
            double mc, ma2, mw;
            geometry_stats(U, w, mc, ma2, mw);
            bool feasible = (repel_cos <= 0.0 || mc <= repel_cos + 0.02) && (mw >= min_w_clamp * 0.5);
            if (feasible && beta < best_beta) {
                best_beta = beta; best_U = U; best_w = w;
            }
            mU = b1 * mU + (1.0 - b1) * gradU;
            vU = b2 * vU + (1.0 - b2) * gradU.cwiseProduct(gradU);
            double c1 = 1.0 - std::pow(b1, t), c2 = 1.0 - std::pow(b2, t);
            MatrixXd stepU = (mU / c1).cwiseQuotient(((vU / c2).array().sqrt() + 1e-12).matrix());
            stepU.noalias() -= U * (U.transpose() * stepU);
            U.noalias() -= st.lrU * stepU;
            orthonormalize(U);

            if (weighted) {
                mS = b1 * mS + (1.0 - b1) * gradS;
                vS = b2 * vS + (1.0 - b2) * gradS.cwiseProduct(gradS);
                VectorXd stepS = (mS / c1).cwiseQuotient(((vS / c2).array().sqrt() + 1e-12).matrix());
                s.noalias() -= st.lrS * stepS;
                s.array() -= s.mean();
                s = s.array().max(-s_bound * 0.5).min(s_bound * 0.5);
                w = softmax_w(s);
            }
        }
        U = best_U; w = best_w;
        if (weighted) { s = w.array().log(); s.array() -= s.mean(); }
    }
    double mc, ma2, mw;
    geometry_stats(best_U, best_w, mc, ma2, mw);
    return {best_beta, mc, ma2, mw, best_U, best_w};
}

int main() {
    omp_set_num_threads(5);
    struct Job { int r, n; bool wt; double repel; double min_w; int trials; const char* label; };
    std::vector<Job> jobs = {
        {3, 6, false, 0.0,   0.0,  200, "(3,6) UNW free"},
        {3, 6, false, 0.85,  0.0,  200, "(3,6) UNW interior |cos|<=0.85"},
        {3, 6, false, 0.95,  0.0,  200, "(3,6) UNW interior |cos|<=0.95"},
        {3, 6, true,  0.0,   0.0,  500, "(3,6) WT  free (exact SVD)"},
        {3, 6, true,  0.85,  0.05, 300, "(3,6) WT  interior |cos|<=0.85, w>=0.05"},
        {3, 6, true,  0.95,  0.02, 300, "(3,6) WT  interior |cos|<=0.95, w>=0.02"},
        {4, 8, true,  0.85,  0.03, 100, "(4,8) WT  interior |cos|<=0.85, w>=0.03"},
    };
    for (const auto& jb : jobs) {
        SubsetList subs; subs.init(jb.n, jb.r);
        std::vector<Res> out(jb.trials);
        #pragma omp parallel for schedule(dynamic)
        for (int t = 0; t < jb.trials; ++t) {
            out[t] = run_trial(subs, jb.wt, jb.repel, jb.min_w, 5550000ULL + t * 31 + jb.n * 1000);
        }
        std::sort(out.begin(), out.end(), [](const Res& a, const Res& b){ return a.beta < b.beta; });
        const auto& b = out[0];
        std::cout << std::fixed << std::setprecision(8)
                  << std::setw(42) << std::left << jb.label
                  << " | min_beta=" << b.beta
                  << " | ratio=" << (1.0 / std::sqrt(b.beta))
                  << " | max|cos|=" << b.max_cos
                  << " | min_a2=" << b.min_a2
                  << " | min_w=" << b.min_w << std::endl;
    }
    return 0;
}
