"""Generate 3 publication-grade 300-DPI figures for Paper 125."""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def fig1_kn3_phase_transition() -> None:
    c1 = json.loads((CERT_DIR / "cert01_kn3_f2_exact_atlas.json").read_text(encoding="utf-8"))
    c2 = json.loads((CERT_DIR / "cert02_kn3_f3_explosion.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.3))

    # Panel A: Analytic rank ar_{F_2}(K_n^(3)) vs ar_{F_3}(K_n^(3))
    ns2 = [r["n"] for r in c1["rows"]]
    ar2 = [-math.log2(float(Fraction(r["bias_exact"]))) for r in c1["rows"]]
    ns3 = [r["n"] for r in c2["rows"]]
    ar3 = [-math.log(float(Fraction(r["bias_exact"])), 3) for r in c2["rows"]]

    ax1.plot(ns2, ar2, "o-", color="#1f77b4", lw=2.0, ms=6.5, label=r"$\mathrm{ar}_{\mathbb{F}_2}(K_n^{(3)})$ (exact, $< 3$)")
    ax1.axhline(3.0, color="#1f77b4", ls="--", lw=1.3, alpha=0.8, label=r"$\mathrm{sr}_{\mathbb{F}_2}(K_n^{(3)}) = 3$ (all $n \geq 3$)")
    ax1.plot(ns3, ar3, "s-", color="#d62728", lw=2.0, ms=6.5, label=r"$\mathrm{ar}_{\mathbb{F}_3}(K_n^{(3)})$ (exact, crosses $3$ at $n=6$)")
    ns_lb = np.arange(3, 10)
    ax1.plot(ns_lb, np.maximum(3, ns_lb - 3), "^:", color="#ff7f0e", lw=1.6, ms=5.5,
             label=r"Odd-$p$ lower bound $\mathrm{sr}_{\mathbb{F}_p}(K_n^{(3)}) \geq \max(3, n - 3)$")
    ax1.annotate(r"$\mathrm{ar}_{\mathbb{F}_3}(K_6^{(3)}) = 3.7306 > 3$",
                 xy=(6, ar3[-1]), xytext=(4.1, 4.55),
                 arrowprops=dict(arrowstyle="->", color="#d62728", lw=1.3),
                 fontsize=8.5, color="#99000d", fontweight="bold")
    ax1.set_xlabel(r"Dimension $n$")
    ax1.set_ylabel("Tensor rank invariant")
    ax1.set_title(r"(a) Char-2 Collapse vs. Odd-Prime Explosion on $K_n^{(3)}$")
    ax1.set_xlim(2.7, 9.3)
    ax1.set_ylim(1.2, 6.4)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper left", framealpha=0.92, fontsize=8.0)

    # Panel B: Exact 3-value slice-rank histogram of K_8^(3) over F_2 vs F_3 at n=6
    r8 = c1["rows"][-1]
    ranks = [0, 2, 6]
    cnts = [r8["slice_rank_histogram"][str(k)] for k in ranks]
    bars = ax2.bar([0, 1, 2], cnts, color=["#2ca02c", "#1f77b4", "#9467bd"], width=0.52, edgecolor="black", lw=0.8)
    ax2.set_xticks([0, 1, 2])
    ax2.set_xticklabels(["Rank 0\n($x \\in \\{0,\\mathbf{1}\\}$)", "Rank 2\n(even wt)", "Rank 6\n(odd wt)"])
    ax2.set_ylabel(r"Slice count in $\mathbb{F}_2^8$ (total $256$)")
    ax2.set_title(r"(b) Exact 3-Value Slice-Rank Spectrum of $K_8^{(3)}$ over $\mathbb{F}_2$")
    ax2.set_ylim(0, 152)
    ax2.grid(axis="y", alpha=0.25)
    for bar, cnt in zip(bars, cnts):
        ax2.text(bar.get_x() + bar.get_width() / 2.0, cnt + 3.0, str(cnt),
                 ha="center", va="bottom", fontweight="bold", fontsize=9.5)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_kn3_phase_transition.png", bbox_inches="tight")
    plt.close(fig)


def fig2_det3_mn_and_fano_atlas() -> None:
    c4 = json.loads((CERT_DIR / "cert04_det3_universal_primes.json").read_text(encoding="utf-8"))
    c6 = json.loads((CERT_DIR / "cert06_mn_qbinomial_atlas.json").read_text(encoding="utf-8"))
    c8 = json.loads((CERT_DIR / "cert08_g2_fano_3form_n7.json").read_text(encoding="utf-8"))
    c9 = json.loads((CERT_DIR / "cert09_rank2_free_maximal_3form_n7.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.3))

    # Panel A: Finite-field analytic rank convergence to geometric rank gr(M_n) = ceil(3n^2/4)
    primes = [2, 3, 5, 7, 11]
    for n, col, mk in [(2, "#1f77b4", "o"), (3, "#d62728", "s"), (4, "#2ca02c", "^")]:
        rows_n = [r for r in c6["rows"] if r["n"] == n]
        gr = rows_n[0]["gr_exact"]
        deficits = [gr - (-math.log(float(Fraction(r["bias_exact"])), r["p"])) for r in rows_n]
        ax1.plot(primes, deficits, marker=mk, color=col, lw=2.0, ms=6.0,
                 label=rf"$M_{n}$ ($\mathrm{{gr}}={gr}$, $\mathrm{{sr}}={n*n}$)")
    # Add det_3 deficit
    ps_d = [r["p"] for r in c4["rows"]]
    def_d3 = [2.0 - (-math.log(float(Fraction(r["bias_exact"])), r["p"])) for r in c4["rows"]]
    ax1.plot(ps_d, def_d3, "D--", color="#9467bd", lw=1.8, ms=5.5,
             label=r"$\det_3$ ($\mathrm{gr}=2$, $\mathrm{sr}=3$)")
    ax1.set_xlabel(r"Prime field modulus $p$")
    ax1.set_ylabel(r"Finite-field deficit $\mathrm{gr}(T) - \mathrm{ar}_{\mathbb{F}_p}(T)$")
    ax1.set_title(r"(a) Exact Finite-Field Deficit $\mathrm{gr} - \mathrm{ar}_{\mathbb{F}_p}$ via $q$-Binomials")
    ax1.set_xticks(primes)
    ax1.set_ylim(0, 2.05)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper right", framealpha=0.92, fontsize=8.3)

    # Panel B: Alternating 3-forms in Lambda^3(F_2^7): G_2 Fano vs Rank-2-Free Maximal
    x = np.arange(4)
    w = 0.36
    rk_keys = ["0", "2", "4", "6"]
    y_fano = [c8["histogram"].get(k, 0) for k in rk_keys]
    y_max = [c9["histogram"].get(k, 0) for k in rk_keys]
    b1 = ax2.bar(x - w / 2, y_fano, width=w, color="#1f77b4", edgecolor="black", lw=0.7,
                 label=r"$G_2$ Fano 3-form ($\mathrm{bias}=29/512$, $\mathrm{ar}=4.142$)")
    b2 = ax2.bar(x + w / 2, y_max, width=w, color="#ff7f0e", edgecolor="black", lw=0.7,
                 label=r"Rank-2-free max ($\mathrm{bias}=95/2048$, $\mathrm{ar}=4.430$)")
    for bars in (b1, b2):
        for bar in bars:
            h = bar.get_height()
            ax2.text(bar.get_x() + bar.get_width() / 2.0, h + 1.5, str(int(h)),
                     ha="center", va="bottom", fontsize=8.5, fontweight="bold")
    ax2.set_xticks(x)
    ax2.set_xticklabels(["Rank 0", "Rank 2", "Rank 4", "Rank 6"])
    ax2.set_ylabel(r"Contraction count in $\mathbb{F}_2^7$ (total $128$)")
    ax2.set_title(r"(b) Exact $\Lambda^3(\mathbb{F}_2^7)$ Contraction-Rank Spectra")
    ax2.set_ylim(0, 82)
    ax2.grid(axis="y", alpha=0.25)
    ax2.legend(loc="upper left", framealpha=0.92, fontsize=8.0)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_det3_mn_and_fano_atlas.png", bbox_inches="tight")
    plt.close(fig)


def fig3_2m_tensor_unbounded_gap() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.3))

    # Panel A: Unbounded separation ar < pr = 1 < sr = d on T_d^(4)
    ds = np.arange(1, 11)
    ar_p2 = [-math.log2(1.0 - 0.5 * (1.0 - 2.0 ** (-d)) ** 2) for d in ds]
    ar_p3 = [-math.log(1.0 - (2.0 / 3.0) * (1.0 - 3.0 ** (-d)) ** 2, 3) for d in ds]
    ax1.plot(ds, ds, "o-", color="#d62728", lw=2.2, ms=6.0, label=r"Slice rank $\mathrm{sr}_{\mathbb{F}}(T_d^{(4)}) = d$ (all fields)")
    ax1.axhline(1.0, color="#2ca02c", ls="--", lw=2.0, label=r"Partition rank $\mathrm{pr}_{\mathbb{F}}(T_d^{(4)}) = 1$ (all fields)")
    ax1.plot(ds, ar_p2, "s-", color="#1f77b4", lw=1.8, ms=5.5, label=r"$\mathrm{ar}_{\mathbb{F}_2}(T_d^{(4)}) \to 1$")
    ax1.plot(ds, ar_p3, "^-.", color="#9467bd", lw=1.7, ms=5.5, label=r"$\mathrm{ar}_{\mathbb{F}_3}(T_d^{(4)}) \to 1$")
    ax1.fill_between(ds, 1.0, ds, where=(ds >= 1), color="#d62728", alpha=0.10)
    ax1.annotate(r"Unbounded $\mathrm{sr}/\mathrm{pr} = d \to \infty$",
                 xy=(7, 7), xytext=(4.8, 3.6),
                 arrowprops=dict(arrowstyle="->", color="#d62728", lw=1.4),
                 fontsize=9, color="#99000d", fontweight="bold")
    ax1.set_xlabel(r"Local dimension $d$")
    ax1.set_ylabel("Rank invariant")
    ax1.set_title(r"(a) Exact Separation $\mathrm{ar} < \mathrm{pr} = 1 < d = \mathrm{sr}$ on $T_d^{(4)}$")
    ax1.set_xlim(0.7, 10.3)
    ax1.set_ylim(0, 10.6)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper left", framealpha=0.92, fontsize=8.0)

    # Panel B: Asymptotic analytic rank ceiling of 2m-tensor T_d^(2m) as d -> inf
    ms = np.arange(2, 8)
    for p, col, mk in [(2, "#1f77b4", "o"), (3, "#ff7f0e", "s"), (5, "#2ca02c", "^"), (11, "#9467bd", "D")]:
        ar_lim = [-math.log(1.0 - ((p - 1.0) / p) ** (m - 1), p) for m in ms]
        ax2.plot(ms, ar_lim, marker=mk, color=col, lw=1.9, ms=6.0, label=rf"$p = {p}$")
    ax2.axhline(1.0, color="#666666", ls=":", lw=1.3, label=r"$\mathrm{pr} = 1$ ceiling")
    ax2.set_xlabel(r"Factor count $m$ (tensor order $2m$)")
    ax2.set_ylabel(r"Asymptotic $\lim_{d\to\infty}\mathrm{ar}_{\mathbb{F}_p}(T_d^{(2m)})$")
    ax2.set_title(r"(b) Exponential Decay of Analytic Rank Ceiling in $2m$-Tensors")
    ax2.set_xticks(ms)
    ax2.set_ylim(0, 1.12)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="upper right", framealpha=0.92, fontsize=8.5)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_2m_tensor_unbounded_gap.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    fig1_kn3_phase_transition()
    fig2_det3_mn_and_fano_atlas()
    fig3_2m_tensor_unbounded_gap()
    print("GENERATED_3_FIGURES_PAPER125")
