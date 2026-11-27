# Exact Analytic, Geometric, Partition, and Slice Rank Separations over Finite Fields

**Author:** Lluis Eriksson  
**Date:** November 27, 2026  
**Licenses:** MIT (code, Lean 4 proofs, tests, certificates) / CC-BY-4.0 (manuscript and figures)  
**Governance:** AIRR-FOUNDER-1.0 (prepared with Google Antigravity assistance)

## Main Results

1. **Theorem 1 (Characteristic-2 vs. Odd-Prime Phase Transition on $K_n^{(3)}$):**
   Over $\mathbb{F}_2$, $\mathrm{sr}_{\mathbb{F}_2}(K_n^{(3)}) = 3$ for all $n \ge 3$, every contraction matrix has rank in $\{0, 2, 2\lfloor(n-1)/2\rfloor\}$, and $\mathrm{bias}_{\mathbb{F}_2}(K_n^{(3)}) = \frac{1}{8} + 7\cdot 2^{-(2\lfloor(n-1)/2\rfloor + 3)} > \frac{1}{8}$ ($\mathrm{ar}_{\mathbb{F}_2} < 3$ uniformly). Over every odd prime $p \ge 3$, $\mathrm{sr}_{\mathbb{F}_p}(K_n^{(3)}) \in [n-3, n]$, with exact $\mathrm{bias}_{\mathbb{F}_3}(K_6^{(3)}) = 8821/531441$ ($\mathrm{ar}_{\mathbb{F}_3} \approx 3.7306 > 3$).
2. **Theorem 2 (Universal $\det_3$ & $M_n$ Biases, Finite-Field Deficits, and $\Lambda^3(\mathbb{F}_2^n)$ Atlas):**
   Exact closed forms $\mathrm{bias}_{\mathbb{F}_p}(\det_3) = p^{-2} + p^{-3} - p^{-5}$ and $\mathrm{bias}_{\mathbb{F}_p}(M_n) = p^{-n^2}\sum_{r=0}^n N_p(n,r)p^{-nr}$ (explicitly $(p^4+3p^3-2p^2-2p+1)/p^7$ for $M_2$), proving strict finite-field deficit $\mathrm{ar}_{\mathbb{F}_p}(M_n) < \lceil 3n^2/4\rceil = \mathrm{gr}(M_n)$ for all $p$ and $n \ge 2$ with $\lim_{p\to\infty}\mathrm{ar}_{\FF_p}(M_n) = \lceil 3n^2/4\rceil$, plus an exact alternating $3$-form atlas separating the $G_2$ Fano $3$-form (`29/512`) from the rank-2-free maximal $3$-form (`95/2048`).
3. **Theorem 3 (Unbounded $2m$-Tensor Separation $\mathrm{ar} < \mathrm{pr} = 1 < d = \mathrm{sr}$):**
   On $T_d^{(2m)} = \prod_{j=1}^m \langle x^{(j)}, y^{(j)}\rangle$, exact $\mathrm{pr}_{\mathbb{F}} = 1$, $\mathrm{sr}_{\mathbb{F}} = d$ over every field $\mathbb{F}$ via $I_{d^m}$-flattening, and $\mathrm{bias}_{\mathbb{F}_p}(T_d^{(2m)}) = 1 - ((p-1)/p)^{m-1}(1 - p^{-d})^m > 1/p$.

## Two-Layer Verification & Reproduction

- **Layer 1 (Lean 4.36.0):** 20 constructive, axiom-free theorems (`0 sorry`, `0 Classical.choice`) in `lean/AnalyticSlicePartitionRank.lean`.
- **Layer 2 (Zero-Float Python):** 16 SHA-256 certificates under `certificates/MANIFEST.json` + 56 adversarial tests in `tests/test_adversarial.py`.

```bash
lean -DwarningAsError=true lean/AnalyticSlicePartitionRank.lean
python verification/verify_tensor_ranks_fp.py
pytest -q
cd paper && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
```
