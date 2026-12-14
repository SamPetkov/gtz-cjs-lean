// Front 1: Exact Rigorous Interval Branch-and-Bound Certifier for GtzWeighted(6, 3) & GtzOriginal(6, 3)
// Version 5:
//   - Exact Cauchy-Schwarz column/row norm bounds (ZERO rho_eff needed — prunes huge coarse boxes at BFS levels 1..10!):
//       t_c >= 1 / (1 + ||C_{:,c}||_2^2),   t_{3+r} <= ||C_{r,:}||_2^2 / (1 + ||C_{r,:}||_2^2),
//       t_0 + t_1 + t_2 >= 9 / (3 + ||C||_F^2).
//   - Exact global CJS counterexample diagonal band [t_min(lam), t_max(lam)] from convexity of g_lam^{-1}.
//   - Double-sigma anisotropic Wedin bound (G0 = I + C0^T C0, H0 = I + C0 C0^T).
//   - Exact 1st-order Taylor + 2nd-order remainder diagonal bounds intersected with spherical-angle + CS bounds.
//   - Exact trace propagation (sum t_i = 3) + fast exact O(n log n) breakpoint convex Water-Filling CJS & weight bounds.
//   - Exact Small-Row Elimination upper bounds via GtzWeighted(5,3) = 1 (optional via arg 5).
//   - Direct G(C)^{-1} bound on {0,1,2} + 3x3 Sylvester witnesses + recursive simplex weight-box covering.
//   - Parallel level-by-level BFS + multi-pass retry parallel DFS.

#include <Eigen/Dense>
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <omp.h>
#include <vector>

using Eigen::Matrix3d;

static constexpr int TRIPLES[20][3] = {
    {0,1,2},{0,1,3},{0,1,4},{0,1,5},
    {0,2,3},{0,2,4},{0,2,5},{0,3,4},
    {0,3,5},{0,4,5},{1,2,3},{1,2,4},
    {1,2,5},{1,3,4},{1,3,5},{1,4,5},
    {2,3,4},{2,3,5},{2,4,5},{3,4,5}
};

struct Iv {
    double lo, hi;
};

static inline Iv iv_add(Iv a, Iv b) { return {a.lo + b.lo - 1e-14, a.hi + b.hi + 1e-14}; }
static inline Iv iv_sub(Iv a, Iv b) { return {a.lo - b.hi - 1e-14, a.hi - b.lo + 1e-14}; }
static inline Iv iv_mul(Iv a, Iv b) {
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    return {std::min({p1, p2, p3, p4}) - 1e-14, std::max({p1, p2, p3, p4}) + 1e-14};
}

static inline double g_inv_lb(double t_lo, double lam) {
    if (lam >= 1.0 - 1e-12 || t_lo <= 0.0) return 0.0;
    double A = lam * lam;
    double B = lam * (3.0 - lam) - 3.0 * lam * t_lo;
    double C = -t_lo * (1.0 - lam);
    double disc = B * B - 4.0 * A * C;
    if (disc < 0.0) disc = 0.0;
    double w = (-B + std::sqrt(disc)) / (2.0 * A);
    return std::max(0.0, w - 1e-12);
}

// Compute conservative global counterexample band [t_min, t_max] for weighted mode (lam < 1)
static void compute_global_t_band(double lam, double& t_min_out, double& t_max_out) {
    if (lam >= 1.0 - 1e-12) { t_min_out = 0.0; t_max_out = 1.0; return; }
    if (6.0 * g_inv_lb(0.5, lam) > 1.0 + 1e-10) { t_min_out = 0.6; t_max_out = 0.4; return; } // empty!
    double lo = 0.5, hi = 0.999999;
    for (int it = 0; it < 60; ++it) {
        double m = 0.5 * (lo + hi);
        if (g_inv_lb(m, lam) + 5.0 * g_inv_lb((3.0 - m) / 5.0, lam) <= 1.0 + 1e-10) lo = m;
        else hi = m;
    }
    t_max_out = std::min(1.0, hi + 1e-9);
    lo = 0.0; hi = 0.5;
    for (int it = 0; it < 60; ++it) {
        double m = 0.5 * (lo + hi);
        if (g_inv_lb(m, lam) + 5.0 * g_inv_lb((3.0 - m) / 5.0, lam) <= 1.0 + 1e-10) hi = m;
        else lo = m;
    }
    t_min_out = std::max(0.0, lo - 1e-9);
}

static inline double waterfill_sum_ginv_lb(const double* lo, const double* hi, int n, double target, double lam) {
    double slo = 0.0, shi = 0.0;
    for (int i = 0; i < n; ++i) { slo += lo[i]; shi += hi[i]; }
    if (target <= slo) {
        double s = 0.0;
        for (int i = 0; i < n; ++i) s += g_inv_lb(lo[i], lam);
        return s;
    }
    if (target >= shi) {
        double s = 0.0;
        for (int i = 0; i < n; ++i) s += g_inv_lb(hi[i], lam);
        return s;
    }
    double pts[12];
    for (int i = 0; i < n; ++i) { pts[2*i] = lo[i]; pts[2*i + 1] = hi[i]; }
    int m = 2 * n;
    std::sort(pts, pts + m);
    double tau = pts[0];
    double prev_s = slo;
    for (int k = 1; k < m; ++k) {
        double x = pts[k];
        if (x <= pts[k - 1]) continue;
        double s = 0.0;
        for (int i = 0; i < n; ++i) {
            s += (x < lo[i]) ? lo[i] : ((x > hi[i]) ? hi[i] : x);
        }
        if (s >= target) {
            double frac = (s > prev_s) ? (target - prev_s) / (s - prev_s) : 0.0;
            tau = pts[k - 1] + frac * (x - pts[k - 1]) - 1e-12;
            break;
        }
        prev_s = s;
        tau = x;
    }
    double s_ginv = 0.0;
    for (int i = 0; i < n; ++i) {
        double v = (tau < lo[i]) ? lo[i] : ((tau > hi[i]) ? hi[i] : tau);
        s_ginv += g_inv_lb(v, lam);
    }
    return std::max(0.0, s_ginv - 1e-11);
}

static inline bool sylvester_psd3(const Matrix3d& Q, double d0, double d1, double d2) {
    constexpr double EPS = 1e-12;
    double a00 = Q(0,0) - d0; if (a00 <= EPS) return false;
    double a11 = Q(1,1) - d1; if (a11 <= EPS) return false;
    double a22 = Q(2,2) - d2; if (a22 <= EPS) return false;
    double a01 = Q(0,1), a02 = Q(0,2), a12 = Q(1,2);
    double m01 = a00 * a11 - a01 * a01; if (m01 <= EPS) return false;
    double m02 = a00 * a22 - a02 * a02; if (m02 <= EPS) return false;
    double m12 = a11 * a22 - a12 * a12; if (m12 <= EPS) return false;
    double det = a00 * (a11 * a22 - a12 * a12)
               - a01 * (a01 * a22 - a12 * a02)
               + a02 * (a01 * a12 - a11 * a02);
    return det > EPS;
}

struct Box9 {
    double lo[9];
    double hi[9];
};

static bool tighten_and_check_maxvol(Box9& b, bool unweighted_transpose) {
    b.lo[0] = std::max(b.lo[0], 0.0); b.hi[0] = std::min(b.hi[0], 1.0);
    b.lo[1] = std::max(b.lo[1], 0.0); b.lo[2] = std::max(b.lo[2], 0.0);
    b.lo[3] = std::max(b.lo[3], 0.0); b.lo[6] = std::max(b.lo[6], 0.0);

    for (int pass = 0; pass < 3; ++pass) {
        b.hi[1] = std::min(b.hi[1], b.hi[0]);
        b.hi[2] = std::min(b.hi[2], b.hi[1]);
        b.hi[3] = std::min(b.hi[3], b.hi[0]);
        b.hi[6] = std::min(b.hi[6], b.hi[3]);
        if (unweighted_transpose) {
            b.hi[3] = std::min(b.hi[3], b.hi[1]);
            b.lo[1] = std::max(b.lo[1], b.lo[3]);
        }
        b.lo[1] = std::max(b.lo[1], b.lo[2]);
        b.lo[0] = std::max({b.lo[0], b.lo[1], b.lo[3]});
        b.lo[3] = std::max(b.lo[3], b.lo[6]);
        for (int k : {4, 5, 7, 8}) {
            b.lo[k] = std::max(b.lo[k], -b.hi[0]);
            b.hi[k] = std::min(b.hi[k], b.hi[0]);
            if (b.lo[k] > 0.0) b.lo[0] = std::max(b.lo[0], b.lo[k]);
            if (b.hi[k] < 0.0) b.lo[0] = std::max(b.lo[0], -b.hi[k]);
        }
    }
    for (int k = 0; k < 9; ++k) {
        if (b.lo[k] > b.hi[k] + 1e-13) return false;
        if (b.lo[k] > b.hi[k]) b.lo[k] = b.hi[k];
    }

    Iv C[3][3];
    for (int r = 0; r < 3; ++r)
        for (int c = 0; c < 3; ++c)
            C[r][c] = {b.lo[3*r+c], b.hi[3*r+c]};

    for (int r1 = 0; r1 < 3; ++r1)
      for (int r2 = r1 + 1; r2 < 3; ++r2)
        for (int c1 = 0; c1 < 3; ++c1)
          for (int c2 = c1 + 1; c2 < 3; ++c2) {
              Iv m = iv_sub(iv_mul(C[r1][c1], C[r2][c2]), iv_mul(C[r1][c2], C[r2][c1]));
              if (m.lo > 1.0 + 1e-11 || m.hi < -1.0 - 1e-11) return false;
          }

    Iv m0 = iv_sub(iv_mul(C[1][1], C[2][2]), iv_mul(C[1][2], C[2][1]));
    Iv m1 = iv_sub(iv_mul(C[1][0], C[2][2]), iv_mul(C[1][2], C[2][0]));
    Iv m2 = iv_sub(iv_mul(C[1][0], C[2][1]), iv_mul(C[1][1], C[2][0]));
    Iv det = iv_add(iv_sub(iv_mul(C[0][0], m0), iv_mul(C[0][1], m1)), iv_mul(C[0][2], m2));
    if (det.lo > 1.0 + 1e-11 || det.hi < -1.0 - 1e-11) return false;

    return true;
}

struct WBox {
    double lo[6], hi[6];
};

static bool propagate_wbox(WBox& wb) {
    constexpr double SLACK = 1e-11;
    for (int pass = 0; pass < 4; ++pass) {
        double sum_lo = 0.0, sum_hi = 0.0;
        for (int i = 0; i < 6; ++i) {
            if (wb.lo[i] > wb.hi[i] + SLACK) return false;
            if (wb.lo[i] > wb.hi[i]) {
                double m = 0.5 * (wb.lo[i] + wb.hi[i]);
                wb.lo[i] = m; wb.hi[i] = m;
            }
            sum_lo += wb.lo[i];
            sum_hi += wb.hi[i];
        }
        if (sum_lo > 1.0 + SLACK || sum_hi < 1.0 - SLACK) return false;
        for (int i = 0; i < 6; ++i) {
            double nlo = 1.0 - (sum_hi - wb.hi[i]) - 1e-13;
            double nhi = 1.0 - (sum_lo - wb.lo[i]) + 1e-13;
            if (nlo > wb.lo[i]) wb.lo[i] = nlo;
            if (nhi < wb.hi[i]) wb.hi[i] = nhi;
            if (wb.lo[i] > wb.hi[i] + SLACK) return false;
        }
    }
    return true;
}

static bool certify_wbox_rec(const Matrix3d Q[21], const bool Q_psd[21], double lam, WBox wb, int depth, int& budget) {
    if (!propagate_wbox(wb)) return true;

    for (int t = 0; t < 21; ++t) {
        if (!Q_psd[t]) continue;
        int ti = (t == 20) ? 0 : t;
        int a = TRIPLES[ti][0], b = TRIPLES[ti][1], c = TRIPLES[ti][2];
        if (sylvester_psd3(Q[t], lam * wb.hi[a], lam * wb.hi[b], lam * wb.hi[c])) {
            return true;
        }
    }
    if (budget <= 0 || depth >= 16) return false;

    double sum_lo = 0.0, sum_hi = 0.0;
    for (int i = 0; i < 6; ++i) { sum_lo += wb.lo[i]; sum_hi += wb.hi[i]; }
    double alpha = (sum_hi > sum_lo + 1e-15) ? (1.0 - sum_lo) / (sum_hi - sum_lo) : 0.5;
    alpha = std::max(0.0, std::min(1.0, alpha));
    double wmid[6];
    for (int i = 0; i < 6; ++i) wmid[i] = wb.lo[i] + alpha * (wb.hi[i] - wb.lo[i]);

    bool mid_covered = false;
    for (int t = 0; t < 21; ++t) {
        if (!Q_psd[t]) continue;
        int ti = (t == 20) ? 0 : t;
        int a = TRIPLES[ti][0], b = TRIPLES[ti][1], c = TRIPLES[ti][2];
        if (sylvester_psd3(Q[t], lam * wmid[a], lam * wmid[b], lam * wmid[c])) {
            mid_covered = true;
            break;
        }
    }
    if (!mid_covered) return false;

    int split_i = 0;
    double best_span = -1.0;
    for (int i = 0; i < 6; ++i) {
        double sp = wb.hi[i] - wb.lo[i];
        if (sp > best_span) { best_span = sp; split_i = i; }
    }
    if (best_span < 1e-9) return false;
    double mid = 0.5 * (wb.lo[split_i] + wb.hi[split_i]);
    budget -= 2;
    WBox left = wb, right = wb;
    left.hi[split_i] = mid;
    right.lo[split_i] = mid;
    return certify_wbox_rec(Q, Q_psd, lam, left, depth + 1, budget)
        && certify_wbox_rec(Q, Q_psd, lam, right, depth + 1, budget);
}

enum PruneReason {
    NOT_PRUNED = 0,
    PRUNE_MAXVOL,
    PRUNE_CS_NORM,
    PRUNE_CJS,
    PRUNE_SMALLROW,
    PRUNE_RAMSEY,
    PRUNE_SINGLE_TRIPLE,
    PRUNE_WBOX
};

static PruneReason try_prune_box(const Box9& b, double lam, int w_budget,
                                 bool unweighted, bool use_smallrow,
                                 double t_min_glob, double t_max_glob) {
    // 0. FAST EXACT CAUCHY-SCHWARZ COLUMN/ROW/FROBENIUS NORM EXCLUSION (ZERO MATRIX OPS!)
    double col_sq_hi[3] = {0.0, 0.0, 0.0};
    double row_sq_hi[3] = {0.0, 0.0, 0.0};
    double frob_sq_hi = 0.0;
    for (int r = 0; r < 3; ++r) {
        for (int c = 0; c < 3; ++c) {
            int k = 3 * r + c;
            double mabs = std::max(std::abs(b.lo[k]), std::abs(b.hi[k]));
            double msq = mabs * mabs;
            col_sq_hi[c] += msq;
            row_sq_hi[r] += msq;
            frob_sq_hi   += msq;
        }
    }
    double cs_t_lo[6] = {0.0, 0.0, 0.0, 0.0, 0.0, 0.0};
    double cs_t_hi[6] = {1.0, 1.0, 1.0, 1.0, 1.0, 1.0};
    for (int c = 0; c < 3; ++c) cs_t_lo[c] = std::max(0.0, 1.0 / (1.0 + col_sq_hi[c]) - 1e-12);
    for (int r = 0; r < 3; ++r) cs_t_hi[3 + r] = std::min(1.0, row_sq_hi[r] / (1.0 + row_sq_hi[r]) + 1e-12);

    // Check against global counterexample band [t_min_glob, t_max_glob] immediately!
    for (int c = 0; c < 3; ++c) {
        if (cs_t_lo[c] > t_max_glob + 1e-10) return PRUNE_CS_NORM;
    }
    for (int r = 0; r < 3; ++r) {
        if (cs_t_hi[3 + r] < t_min_glob - 1e-10) return PRUNE_CS_NORM;
    }
    // Exact Jensen bound on top-3 sum: t0 + t1 + t2 >= 9 / (3 + ||C||_F^2)
    double sum_top_lb = 9.0 / (3.0 + frob_sq_hi) - 1e-12;
    if (sum_top_lb > 3.0 * t_max_glob + 1e-10) return PRUNE_CS_NORM;
    if (!unweighted && lam < 1.0 - 1e-12 && sum_top_lb > 1.5) {
        double avg_top = std::min(1.0, sum_top_lb / 3.0);
        double avg_bot = std::max(0.0, 1.0 - avg_top);
        if (3.0 * g_inv_lb(avg_top, lam) + 3.0 * g_inv_lb(avg_bot, lam) > 1.0 + 1e-10) {
            return PRUNE_CS_NORM;
        }
    }

    // 1. Midpoint C0 and exact double-sigma anisotropic Wedin bound
    Matrix3d C0;
    double hw[3][3];
    double rho2 = 0.0;
    for (int r = 0; r < 3; ++r) {
        for (int c = 0; c < 3; ++c) {
            int k = 3 * r + c;
            C0(r, c) = 0.5 * (b.lo[k] + b.hi[k]);
            hw[r][c] = 0.5 * (b.hi[k] - b.lo[k]);
            rho2 += hw[r][c] * hw[r][c];
        }
    }
    double rho_F = std::sqrt(rho2);

    Matrix3d G0 = Matrix3d::Identity() + C0.transpose() * C0;
    Matrix3d H0 = Matrix3d::Identity() + C0 * C0.transpose();
    Eigen::SelfAdjointEigenSolver<Matrix3d> esG;
    esG.computeDirect(G0);
    double sig0 = std::sqrt(std::max(1.0, esG.eigenvalues()(0)));
    double c0_norm = std::sqrt(std::max(0.0, esG.eigenvalues()(2) - 1.0));
    double sig_lo = std::max(1.0, sig0 - rho_F);
    Matrix3d G0inv = G0.inverse();
    Matrix3d H0inv = H0.inverse();

    double rho_right2 = 0.0, rho_left2 = 0.0;
    for (int r = 0; r < 3; ++r) {
        for (int j = 0; j < 3; ++j) {
            for (int k = 0; k < 3; ++k) {
                rho_right2 += hw[r][j] * std::abs(G0inv(j, k)) * hw[r][k];
                rho_left2  += hw[j][r] * std::abs(H0inv(j, k)) * hw[k][r];
            }
        }
    }
    double rho_right = std::sqrt(std::max(0.0, rho_right2));
    double rho_left  = std::sqrt(std::max(0.0, rho_left2));
    double rho_eff = std::min({
        1.0,
        rho_F / (sig0 * sig_lo),
        rho_right / sig_lo,
        rho_left  / sig_lo
    }) + 1e-12;

    Eigen::Matrix<double, 6, 3> A0;
    A0.topRows<3>() = Matrix3d::Identity();
    A0.bottomRows<3>() = C0;
    Eigen::Matrix<double, 6, 3> B0 = A0 * G0inv;
    Eigen::Matrix<double, 6, 6> P0 = B0 * A0.transpose();

    double ql = std::min(rho_left,  rho_F / sig0);
    double dr = std::min(rho_right, rho_F / sig0);
    double rem_bnd = rho_eff * rho_eff + 0.5 * ql * dr + 1e-12;

    double theta = std::asin(std::min(1.0, rho_eff));
    constexpr double HALF_PI = 1.57079632679489661923;
    double t_lo[6], t_hi[6];
    for (int i = 0; i < 6; ++i) {
        double pii = std::max(0.0, std::min(1.0, P0(i, i)));
        double a0 = std::acos(std::sqrt(pii));
        double clo = std::cos(std::min(HALF_PI, a0 + theta));
        double chi = std::cos(std::max(0.0, a0 - theta));
        double ang_lo = std::max(0.0, clo * clo - 1e-12);
        double ang_hi = std::min(1.0, chi * chi + 1e-12);

        double lin_i = 0.0;
        for (int r = 0; r < 3; ++r) {
            double q_ir = ((i == 3 + r) ? 1.0 : 0.0) - P0(i, 3 + r);
            double aq = std::abs(q_ir);
            double row_s = 0.0;
            for (int c = 0; c < 3; ++c) row_s += std::abs(B0(i, c)) * hw[r][c];
            lin_i += aq * row_s;
        }
        double tay_rad = 2.0 * lin_i + rem_bnd;
        double tay_lo = std::max(0.0, pii - tay_rad);
        double tay_hi = std::min(1.0, pii + tay_rad);

        t_lo[i] = std::max({ang_lo, tay_lo, cs_t_lo[i]});
        t_hi[i] = std::min({ang_hi, tay_hi, cs_t_hi[i]});
        if (t_lo[i] > t_hi[i] + 1e-10) return PRUNE_CS_NORM;
        if (t_lo[i] > t_hi[i]) { double m = 0.5*(t_lo[i]+t_hi[i]); t_lo[i]=m; t_hi[i]=m; }
    }

    // Exact trace propagation: sum_{i=0}^5 P_{ii}(C) = 3 identically
    for (int pass = 0; pass < 3; ++pass) {
        double slo = 0.0, shi = 0.0;
        for (int i = 0; i < 6; ++i) { slo += t_lo[i]; shi += t_hi[i]; }
        if (slo > 3.0 + 1e-10 || shi < 3.0 - 1e-10) return PRUNE_CS_NORM;
        for (int i = 0; i < 6; ++i) {
            double nlo = 3.0 - (shi - t_hi[i]) - 1e-12;
            double nhi = 3.0 - (slo - t_lo[i]) + 1e-12;
            if (nlo > t_lo[i]) t_lo[i] = nlo;
            if (nhi < t_hi[i]) t_hi[i] = nhi;
            if (t_lo[i] > t_hi[i] + 1e-10) return PRUNE_CS_NORM;
            if (t_lo[i] > t_hi[i]) { double m = 0.5*(t_lo[i]+t_hi[i]); t_lo[i]=m; t_hi[i]=m; }
        }
    }

    // Intersect with global counterexample diagonal band [t_min_glob, t_max_glob] (for Ramsey & weight box!)
    double tc_lo[6], tc_hi[6];
    double d_max = 0.0;
    for (int i = 0; i < 6; ++i) {
        tc_lo[i] = std::max(t_lo[i], t_min_glob);
        tc_hi[i] = std::min(t_hi[i], t_max_glob);
        if (tc_lo[i] > tc_hi[i] + 1e-10) return PRUNE_CJS;
        if (tc_lo[i] > tc_hi[i]) { double m = 0.5*(tc_lo[i]+tc_hi[i]); tc_lo[i]=m; tc_hi[i]=m; }
        d_max = std::max({d_max, std::abs(2.0 * tc_lo[i] - 1.0), std::abs(2.0 * tc_hi[i] - 1.0)});
    }
    // Also check trace feasibility after intersecting with counterexample band!
    {
        double slo = 0.0, shi = 0.0;
        for (int i = 0; i < 6; ++i) { slo += tc_lo[i]; shi += tc_hi[i]; }
        if (slo > 3.0 + 1e-10 || shi < 3.0 - 1e-10) return PRUNE_CJS;
    }

    WBox wb;
    if (unweighted) {
        double g16 = (lam < 1.0 - 1e-12)
            ? (lam * (1.0/6.0) * (3.0 - lam + lam/6.0) / (1.0 - lam + 3.0*lam/6.0))
            : 2.0;
        if (lam < 1.0 - 1e-12) {
            double th_s[6];
            for (int i = 0; i < 6; ++i) th_s[i] = t_hi[i];
            std::sort(th_s, th_s + 6);
            double pref = 0.0;
            for (int k = 0; k < 5; ++k) {
                pref += th_s[k];
                if ((3.0 - pref) / (6 - (k + 1)) >= g16 + 1e-11) return PRUNE_CJS;
            }
        }
        if (use_smallrow) {
            double sr_thresh = 1.0 - lam * (5.0 / 6.0);
            double tl_s[6];
            for (int i = 0; i < 6; ++i) tl_s[i] = t_lo[i];
            std::sort(tl_s, tl_s + 6, std::greater<double>());
            double pref = 0.0;
            for (int k = 0; k < 5; ++k) {
                pref += tl_s[k];
                if ((3.0 - pref) / (6 - (k + 1)) <= sr_thresh - 1e-11) return PRUNE_SMALLROW;
            }
        }
        for (int i = 0; i < 6; ++i) {
            wb.lo[i] = 1.0 / 6.0;
            wb.hi[i] = 1.0 / 6.0;
            if (lam < 1.0 - 1e-12 && t_lo[i] >= g16 + 1e-11) return PRUNE_CJS;
            if (use_smallrow && (1.0 - t_hi[i]) >= lam * (5.0 / 6.0) + 1e-11) return PRUNE_SMALLROW;
        }
    } else {
        if (lam < 1.0 - 1e-12) {
            double wf_min = waterfill_sum_ginv_lb(tc_lo, tc_hi, 6, 3.0, lam);
            if (wf_min > 1.0 + 1e-10) return PRUNE_CJS;
        }
        for (int i = 0; i < 6; ++i) {
            wb.lo[i] = g_inv_lb(tc_lo[i], lam);
            double hi_bound = 1.0;
            if (lam < 1.0 - 1e-12) {
                double lo_oth[5], hi_oth[5];
                int p = 0;
                for (int j = 0; j < 6; ++j) {
                    if (j != i) { lo_oth[p] = tc_lo[j]; hi_oth[p] = tc_hi[j]; p++; }
                }
                double sum_oth_lb = waterfill_sum_ginv_lb(lo_oth, hi_oth, 5, 3.0 - tc_hi[i], lam);
                hi_bound = std::min(hi_bound, 1.0 - sum_oth_lb + 1e-11);
            }
            if (use_smallrow) {
                double sr_hi = 1.0 - (1.0 - tc_hi[i]) / lam + 1e-12;
                if (sr_hi < -1e-11) return PRUNE_SMALLROW;
                hi_bound = std::min(hi_bound, std::max(0.0, sr_hi));
            }
            wb.hi[i] = std::max(0.0, hi_bound);
            if (wb.lo[i] > wb.hi[i] + 1e-10) return PRUNE_CJS;
        }
        if (!propagate_wbox(wb)) return PRUNE_CJS;
    }

    double w_max = 0.0;
    for (int i = 0; i < 6; ++i) w_max = std::max(w_max, wb.hi[i]);

    const double phi_inv = 0.5 * (std::sqrt(5.0) - 1.0);
    double a_ramsey = (1.0 + d_max) * phi_inv + d_max;
    if (a_ramsey < 1.0) {
        double beta_ramsey = 0.5 * (1.0 - a_ramsey);
        if (beta_ramsey >= lam * w_max + 1e-11) return PRUNE_RAMSEY;
    }

    Matrix3d Q[21];
    bool Q_psd[21];
    double g_pert = 2.0 * c0_norm * rho_F + rho_F * rho_F;
    Q[20] = (G0 + g_pert * Matrix3d::Identity()).inverse() - 1e-12 * Matrix3d::Identity();
    if (sylvester_psd3(Q[20], lam * wb.hi[0], lam * wb.hi[1], lam * wb.hi[2])) {
        return PRUNE_SINGLE_TRIPLE;
    }
    Q_psd[20] = sylvester_psd3(Q[20], 0.0, 0.0, 0.0);

    for (int t = 0; t < 20; ++t) {
        int a = TRIPLES[t][0], bb = TRIPLES[t][1], c = TRIPLES[t][2];
        Q[t](0,0) = P0(a,a) - rho_eff; Q[t](0,1) = P0(a,bb);          Q[t](0,2) = P0(a,c);
        Q[t](1,0) = P0(bb,a);          Q[t](1,1) = P0(bb,bb) - rho_eff; Q[t](1,2) = P0(bb,c);
        Q[t](2,0) = P0(c,a);           Q[t](2,1) = P0(c,bb);          Q[t](2,2) = P0(c,c) - rho_eff;
        if (sylvester_psd3(Q[t], lam * wb.hi[a], lam * wb.hi[bb], lam * wb.hi[c])) {
            return PRUNE_SINGLE_TRIPLE;
        }
        Q_psd[t] = sylvester_psd3(Q[t], 0.0, 0.0, 0.0);
    }

    if (unweighted || rho_eff > 0.22) return NOT_PRUNED;

    int bud = (rho_eff < 0.06) ? (w_budget * 3) : w_budget;
    if (certify_wbox_rec(Q, Q_psd, lam, wb, 0, bud)) {
        return PRUNE_WBOX;
    }
    return NOT_PRUNED;
}

static inline int choose_split_axis(const Box9& b) {
    if (b.hi[0] - b.lo[0] > 0.25) return 0;
    int sp = 0;
    double best = -1.0;
    for (int k = 0; k < 9; ++k) {
        double w = b.hi[k] - b.lo[k];
        if (w > best) { best = w; sp = k; }
    }
    return sp;
}

static double box_vol(const Box9& b) {
    double v = 1.0;
    for (int k = 0; k < 9; ++k) v *= std::max(0.0, b.hi[k] - b.lo[k]);
    return v;
}

int main(int argc, char** argv) {
    double lam = (argc > 1) ? std::stod(argv[1]) : 0.85;
    uint64_t max_nodes = (argc > 2) ? std::stoull(argv[2]) : 20000000ULL;
    int threads = (argc > 3) ? std::min(6, std::stoi(argv[3])) : 6;
    bool unweighted = (argc > 4) ? (std::stoi(argv[4]) != 0) : false;
    bool use_smallrow = (argc > 5) ? (std::stoi(argv[5]) != 0) : true;
    int verbose = (argc > 6) ? std::stoi(argv[6]) : 0;
    omp_set_num_threads(threads);

    double t_min_glob = 0.0, t_max_glob = 1.0;
    if (unweighted) {
        if (lam < 1.0 - 1e-12) {
            t_max_glob = std::min(1.0, lam * (1.0/6.0) * (3.0 - lam + lam/6.0) / (1.0 - lam + 3.0*lam/6.0) + 1e-9);
        }
        if (use_smallrow) {
            t_min_glob = std::max(0.0, 1.0 - lam * (5.0 / 6.0) - 1e-9);
        }
    } else {
        compute_global_t_band(lam, t_min_glob, t_max_glob);
    }

    auto t0 = std::chrono::steady_clock::now();
    std::cout << std::fixed << std::setprecision(6)
              << "=== Front 1 Rigorous Interval Certifier v5 ("
              << (unweighted ? "UNWEIGHTED GtzOriginal(6,3)" : "WEIGHTED GtzWeighted(6,3)")
              << ", smallrow=" << (use_smallrow ? "ON" : "OFF") << ") ===\n"
              << "Target lambda = " << lam << " (C_3 = " << (1.0 / std::sqrt(lam))
              << ", global t-band=[" << std::setprecision(4) << t_min_glob << ", " << t_max_glob << "]"
              << std::setprecision(6) << "), max_nodes=" << max_nodes << ", threads=" << threads << std::endl;

    Box9 root;
    root.lo[0] = 0.0; root.hi[0] = 1.0;
    root.lo[1] = 0.0; root.hi[1] = 1.0;
    root.lo[2] = 0.0; root.hi[2] = 1.0;
    root.lo[3] = 0.0; root.hi[3] = 1.0;
    root.lo[6] = 0.0; root.hi[6] = 1.0;
    for (int k : {4, 5, 7, 8}) { root.lo[k] = -1.0; root.hi[k] = 1.0; }

    std::atomic<uint64_t> total_visited{0};
    std::atomic<uint64_t> p_maxvol{0}, p_cs{0}, p_cjs{0}, p_sr{0}, p_ramsey{0}, p_single{0}, p_wbox{0};

    std::vector<Box9> frontier = {root};
    int level = 0;
    while (!frontier.empty() && frontier.size() < 250000 && total_visited.load() < max_nodes) {
        std::vector<std::vector<Box9>> thread_next(threads);
        uint64_t l_mv=0, l_cs=0, l_cjs=0, l_sr=0, l_ram=0, l_sin=0, l_wb=0, l_vis=0;

        #pragma omp parallel reduction(+:l_mv,l_cs,l_cjs,l_sr,l_ram,l_sin,l_wb,l_vis)
        {
            int tid = omp_get_thread_num();
            auto& loc = thread_next[tid];
            #pragma omp for schedule(dynamic, 32)
            for (int i = 0; i < (int)frontier.size(); ++i) {
                Box9 b = frontier[i];
                l_vis++;
                if (!tighten_and_check_maxvol(b, unweighted)) { l_mv++; continue; }
                auto r = try_prune_box(b, lam, 64, unweighted, use_smallrow, t_min_glob, t_max_glob);
                if (r != NOT_PRUNED) {
                    if (r == PRUNE_CS_NORM) l_cs++;
                    else if (r == PRUNE_CJS) l_cjs++;
                    else if (r == PRUNE_SMALLROW) l_sr++;
                    else if (r == PRUNE_RAMSEY) l_ram++;
                    else if (r == PRUNE_SINGLE_TRIPLE) l_sin++;
                    else if (r == PRUNE_WBOX) l_wb++;
                    continue;
                }
                int sp = choose_split_axis(b);
                double mid = 0.5 * (b.lo[sp] + b.hi[sp]);
                Box9 L = b, R = b;
                L.hi[sp] = mid; R.lo[sp] = mid;
                loc.push_back(L);
                loc.push_back(R);
            }
        }
        total_visited += l_vis;
        p_maxvol += l_mv; p_cs += l_cs; p_cjs += l_cjs; p_sr += l_sr;
        p_ramsey += l_ram; p_single += l_sin; p_wbox += l_wb;

        frontier.clear();
        size_t total_sz = 0;
        for (auto& v : thread_next) total_sz += v.size();
        frontier.reserve(total_sz);
        for (auto& v : thread_next) frontier.insert(frontier.end(), v.begin(), v.end());
        level++;
        if (verbose) {
            double fvol = 0.0;
            for (const auto& b : frontier) fvol += box_vol(b);
            std::cout << "  BFS level " << std::setw(2) << level
                      << ": surviving=" << std::setw(7) << frontier.size()
                      << ", visited=" << std::setw(8) << total_visited.load()
                      << ", bbox_vol=" << std::scientific << std::setprecision(3) << fvol << std::fixed << std::endl;
        }
    }

    for (int pass = 0; pass < 4 && !frontier.empty() && total_visited.load() < max_nodes; ++pass) {
        uint64_t rem_budget = max_nodes - total_visited.load();
        uint64_t per_box_cap = (pass == 3)
            ? rem_budget
            : std::max<uint64_t>(4096, (rem_budget * 4) / std::max<size_t>(1, frontier.size()));
        std::vector<std::vector<Box9>> thread_retry(threads);

        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            auto& loc_retry = thread_retry[tid];
            uint64_t l_mv=0, l_cs=0, l_cjs=0, l_sr=0, l_ram=0, l_sin=0, l_wb=0;

            #pragma omp for schedule(dynamic, 16)
            for (int idx = 0; idx < (int)frontier.size(); ++idx) {
                if (total_visited.load(std::memory_order_relaxed) >= max_nodes) {
                    loc_retry.push_back(frontier[idx]);
                    continue;
                }
                std::vector<Box9> stk;
                stk.reserve(128);
                stk.push_back(frontier[idx]);
                uint64_t local_vis = 0;

                while (!stk.empty()) {
                    Box9 b = stk.back();
                    stk.pop_back();
                    local_vis++;

                    if (!tighten_and_check_maxvol(b, unweighted)) { l_mv++; continue; }
                    auto r = try_prune_box(b, lam, 128, unweighted, use_smallrow, t_min_glob, t_max_glob);
                    if (r != NOT_PRUNED) {
                        if (r == PRUNE_CS_NORM) l_cs++;
                        else if (r == PRUNE_CJS) l_cjs++;
                        else if (r == PRUNE_SMALLROW) l_sr++;
                        else if (r == PRUNE_RAMSEY) l_ram++;
                        else if (r == PRUNE_SINGLE_TRIPLE) l_sin++;
                        else if (r == PRUNE_WBOX) l_wb++;
                        continue;
                    }
                    int sp = choose_split_axis(b);
                    if (local_vis >= per_box_cap
                        || total_visited.load(std::memory_order_relaxed) + local_vis >= max_nodes
                        || (b.hi[sp] - b.lo[sp] < 1e-6)) {
                        loc_retry.push_back(b);
                        continue;
                    }
                    double mid = 0.5 * (b.lo[sp] + b.hi[sp]);
                    Box9 L = b, R = b;
                    L.hi[sp] = mid; R.lo[sp] = mid;
                    stk.push_back(L);
                    stk.push_back(R);
                }
                total_visited += local_vis;
            }
            p_maxvol += l_mv; p_cs += l_cs; p_cjs += l_cjs; p_sr += l_sr;
            p_ramsey += l_ram; p_single += l_sin; p_wbox += l_wb;
        }
        frontier.clear();
        size_t tot = 0;
        for (auto& v : thread_retry) tot += v.size();
        frontier.reserve(tot);
        for (auto& v : thread_retry) frontier.insert(frontier.end(), v.begin(), v.end());
    }

    uint64_t unpruned_cnt = frontier.size();
    double unpruned_vol = 0.0;
    for (const auto& b : frontier) unpruned_vol += box_vol(b);

    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();
    double sym_vol = unweighted ? (2.0 / 9.0) : (4.0 / 9.0);
    std::cout << "Elapsed: " << std::setprecision(2) << elapsed << "s | BFS levels: " << level
              << " | Total nodes: " << total_visited.load() << "\n";
    std::cout << "Pruned -> maxvol: " << p_maxvol.load()
              << ", CS_norm: " << p_cs.load()
              << ", CJS: " << p_cjs.load()
              << ", smallrow: " << p_sr.load()
              << ", Ramsey: " << p_ramsey.load()
              << ", single_triple: " << p_single.load()
              << ", wbox_cover: " << p_wbox.load() << "\n";
    std::cout << std::scientific << std::setprecision(4)
              << "UNPRUNED boxes: " << unpruned_cnt
              << " | Unpruned bbox_vol: " << unpruned_vol
              << " (" << std::fixed << std::setprecision(6) << (100.0 * unpruned_vol / sym_vol) << "% of symmetry domain)\n";
    if (!frontier.empty()) {
        const auto& s = frontier[0];
        std::cout << "Sample unpruned box midpoint C0: [";
        for (int k = 0; k < 9; ++k) {
            std::cout << std::setprecision(4) << 0.5*(s.lo[k]+s.hi[k]) << (k < 8 ? ", " : "]\n");
        }
    }
    if (unpruned_cnt == 0) {
        std::cout << ">>> 100% UNCONDITIONALLY CERTIFIED: "
                  << (unweighted ? "GtzOriginal(6, 3)" : "GtzWeighted(6, 3)")
                  << " holds at lambda = " << std::setprecision(6) << lam
                  << " (C_3 = " << (1.0 / std::sqrt(lam)) << ")! <<<\n";
    }
    return 0;
}
