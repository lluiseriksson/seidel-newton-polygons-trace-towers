#!/usr/bin/env python3
"""
Generate publication-quality 3-panel figure (300 DPI PDF + PNG) for:
  "Newton Polygons, Exact p-Adic Trace Towers, and Multiplicities of Real and Complex Seidel Matrices"
"""

from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def v2(n):
    e = 0
    while n > 0 and n % 2 == 0:
        n //= 2
        e += 1
    return e


def is_pow2(n):
    return n > 0 and (n & (n - 1)) == 0


def main():
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9,
        "axes.titlesize": 10,
        "axes.labelsize": 9,
        "legend.fontsize": 7.8,
        "xtick.labelsize": 8,
        "ytick.labelsize": 8,
    })

    fig, axes = plt.subplots(1, 3, figsize=(13.2, 4.1), dpi=300)

    # ------------------------------------------------------------------
    # Panel (a): Lower Newton Polygons across Z (mu_2), Z[i] (mu_4), Z[w] (mu_3)
    # ------------------------------------------------------------------
    ax = axes[0]
    j_vals = np.arange(0, 10)
    # Real even N=9? Use N=6 (divisible by both 2 and 3!)
    j6 = np.arange(0, 7)
    real_even = np.array([0, 1, 2, 3, 4, 5, 6], dtype=float)          # slope 1 (v_2)
    gauss_even = np.array([0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0])          # slope 1/2 (v_2)
    eisen_div3 = np.array([0, 1/3, 2/3, 1.0, 1.5, 2.0, 2.5])          # slope 1/3 on [0,3], then 1/2!
    # Plot exact integer lower vertices for N=6
    ax.plot([0, 6], [0, 6], "-o", color="#1b4f72", lw=2.0, ms=5, label=r"Real $\mu_2$ ($N$ even): slope $1$")
    ax.plot([0, 1, 6], [0, 0, 5], "--s", color="#2e86c1", lw=1.6, ms=4.5, label=r"Real $\mu_2$ ($N$ odd): $0$ then $1$")
    ax.plot([0, 6], [0, 3], "-^", color="#117864", lw=2.0, ms=5, label=r"Gaussian $\mu_4$ ($N$ even): slope $1/2$")
    ax.plot([0, 3, 6], [0, 1, 2.5], "-D", color="#b03a2e", lw=2.2, ms=5.5,
            label=r"Eisenstein $\mu_3$ ($3\mid N$): $\mathbf{1/3}$ then $1/2$")
    ax.annotate("Antisymmetry break $(3,1)$:\nmin slope $1/3$, defect $\\leq 1/2$", xy=(3, 1.0), xytext=(2.85, 0.2),
                fontsize=7.3, color="#922b21", fontweight="bold",
                arrowprops=dict(arrowstyle="->", color="#922b21", lw=1.1))
    ax.set_title(r"(a) Exact $p$-Adic Newton Polygons ($N = 6$)")
    ax.set_xlabel(r"Coefficient index $j$ in $\chi_A(x) = \sum (-1)^j e_j x^{N-j}$")
    ax.set_ylabel(r"Lower valuation envelope $v_p(e_j)$")
    ax.set_xlim(-0.2, 6.3)
    ax.set_ylim(-0.3, 6.4)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92)

    # ------------------------------------------------------------------
    # Panel (b): Exact 2-Adic & 3-Adic Trace Tower Valuations (k = 3..24)
    # ------------------------------------------------------------------
    ax = axes[1]
    ks = np.arange(3, 25)
    real_even_v2 = np.array([k + 2 if is_pow2(int(k)) else k for k in ks])
    real_odd_v2 = np.array([2 + v2(int(k)) for k in ks])
    gauss_even_v2 = np.array([k // 2 + 2 if is_pow2(int(k)) else k // 2 + 1 for k in ks])
    gauss_odd_v2 = np.array([1 if k % 2 else (3 if k == 4 else 2 + v2(int(k))) for k in ks])
    eisen_div3_v3 = np.array([k // 3 + 1 for k in ks])

    ax.plot(ks, real_even_v2, "-o", color="#1b4f72", lw=1.8, ms=4, label=r"Real ($N$ even): $k + 2\cdot\mathbf{1}_{k=2^a}$")
    ax.plot(ks, gauss_even_v2, "-^", color="#117864", lw=1.7, ms=4, label=r"Gaussian ($N$ even): $\lfloor k/2\rfloor+1$ (+1 at $2^a$)")
    ax.plot(ks, eisen_div3_v3, "-D", color="#b03a2e", lw=1.7, ms=4, label=r"Eisenstein ($3\mid N$): $\lfloor k/3\rfloor+1$ ($v_3$)")
    ax.plot(ks, real_odd_v2, "--s", color="#2e86c1", lw=1.5, ms=3.8, label=r"Real ($N$ odd): $2+v_2(k)$")
    ax.plot(ks, gauss_odd_v2, ":x", color="#7d3c98", lw=1.5, ms=4.5, label=r"Gaussian ($N$ odd): crossover at $k=4$")

    # Highlight power-of-2 spikes at k=4, 8, 16
    for kp in [4, 8, 16]:
        ax.scatter([kp], [kp + 2], s=55, facecolors="none", edgecolors="#d35400", linewidths=1.5, zorder=6)
    ax.annotate("Witt $2^a$ spikes\n($+2$ locked parity)", xy=(16, 18), xytext=(15.2, 12.6),
                fontsize=7.6, color="#ba4a00", fontweight="bold",
                arrowprops=dict(arrowstyle="->", color="#ba4a00", lw=1.1))

    ax.set_title(r"(b) Exact $p$-Adic Trace Towers $v_p(\gcd(\mathrm{Tr}(A^k)-N^k))$")
    ax.set_xlabel(r"Moment exponent $k$")
    ax.set_ylabel(r"Exact $p$-adic valuation $v_p$")
    ax.set_xlim(2.5, 24.5)
    ax.set_ylim(0, 26)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92)

    # ------------------------------------------------------------------
    # Panel (c): Beyond-Mod-24 Quartic (r = 4) Kill on Icosahedral D_5 (d=6, N=8)
    # ------------------------------------------------------------------
    ax = axes[2]
    # Plot the feasible (e3, e4) region for f(x) = x^4 - 4x^3 - 12x^2 - e3 x + e4 with 4 real roots <= 1+sqrt(5)
    # The three integer points are (-73, -84), (-72, -81), (-71, -78)
    e3_grid = np.linspace(-74.0, -70.0, 200)
    mu = 1.0 + np.sqrt(5.0)
    # Lower bound from f(mu) >= 0: e4 >= -(mu^4 - 4 mu^3 - 12 mu^2 - e3 mu)
    g0 = mu**4 - 4*mu**3 - 12*mu**2
    e4_lb = -(g0 - e3_grid * mu)
    # Upper bound from D <= 0: 64 e4 <= 16*(-12)^2 - 16*(-4)^2*(-12) + 16*(-4)*(-e3) + 3*(-4)^4
    # = 2304 + 3072 + 64 e3 + 768 = 6144 + 64 e3 => e4 <= 96 + e3! Wait: compute exact disc=0 upper envelope!
    # For each e3, find exact interval of e4 where quarticDisc >= 0 and e4 >= e4_lb
    e3_feas = []
    e4_lo_env = []
    e4_hi_env = []
    for e3 in e3_grid:
        # local extrema of g(x) = x^4 - 4x^3 - 12x^2 - e3 x
        rts = np.roots([4.0, -12.0, -24.0, -e3])
        if np.any(np.abs(rts.imag) > 1e-8):
            continue
        cr = np.sort(rts.real)
        g = lambda x: x**4 - 4*x**3 - 12*x**2 - e3*x
        ub = min(-g(cr[0]), -g(cr[2]))
        lb = max(-g(cr[1]), -(g0 - e3 * mu))
        if ub >= lb - 1e-9:
            e3_feas.append(e3)
            e4_lo_env.append(lb)
            e4_hi_env.append(ub)

    e3_feas = np.array(e3_feas)
    e4_lo_env = np.array(e4_lo_env)
    e4_hi_env = np.array(e4_hi_env)
    ax.fill_between(e3_feas, e4_lo_env, e4_hi_env, color="#d6eaf8", alpha=0.85, label=r"Real-rooted quartics $\leq 1+\sqrt{5}$")
    ax.plot(e3_feas, e4_lo_env, color="#1f618d", lw=1.2)
    ax.plot(e3_feas, e4_hi_env, color="#1f618d", lw=1.2)

    # Show 2-adic lattice lines e3 = 0 mod 8 (e3 = -72) and e4 = 0 mod 16 (e4 = -80, -96)
    ax.axvline(-72, color="#117864", ls="--", lw=1.3, label=r"Newton $8\mid e_3$ ($e_3=-72$)")
    ax.axhline(-80, color="#117864", ls=":", lw=1.5, label=r"Newton $16\mid e_4$ ($e_4=-80$)")
    ax.scatter([-72], [-80], marker="*", s=110, color="#117864", zorder=7, label=r"Nearest $(8\mathbb{Z}\times 16\mathbb{Z})$ point (outside!)")

    # Plot the 3 integer points
    ax.scatter([-73, -71], [-84, -78], s=50, color="#7f8c8d", marker="o", zorder=6, label="Integer cands killed by mod 12")
    ax.scatter([-72], [-81], s=75, color="#c0392b", marker="X", zorder=8, label=r"Unique mod-24 survivor $(-72,-81)$")

    ax.annotate("$(-72,-81)$: passes mod 24!\nKilled by $e_4 \\equiv 15$ (mod 16)\n& $\\mathrm{Tr}(A^4)-8^4 \\equiv 4$ (mod 64)",
                xy=(-72, -81), xytext=(-73.78, -78.8),
                fontsize=7.2, color="#922b21", fontweight="bold",
                arrowprops=dict(arrowstyle="->", color="#922b21", lw=1.1))

    ax.set_title(r"(c) $D_5$ ($\alpha=1/\sqrt{5}$), $d=6, N_0=8$ ($r=4$ Kill)")
    ax.set_xlabel(r"Cubic coefficient $e_3$")
    ax.set_ylabel(r"Quartic constant term $e_4$")
    ax.set_xlim(-73.9, -70.6)
    ax.set_ylim(-85.0, -76.5)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="lower right", fontsize=7.0, frameon=True, framealpha=0.92)

    plt.tight_layout()
    out_dir = Path(__file__).resolve().parent.parent / "paper" / "figures"
    out_dir.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_dir / "fig1_seidel_newton.pdf", bbox_inches="tight")
    fig.savefig(out_dir / "fig1_seidel_newton.png", dpi=300, bbox_inches="tight")
    print(f"Saved figures to {out_dir}")


if __name__ == "__main__":
    main()
