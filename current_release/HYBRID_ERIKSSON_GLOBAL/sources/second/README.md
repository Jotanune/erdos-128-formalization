# Erdős Problem #128 Below $\frac{1}{40}$: The 4-Seed $2K_2$ Matching-Intersection Decomposition, Mantel–Bipartite Universal Partition Sharpening, and Complete Resolution of the Clebsch Barrier

[![Lean 4 & Zero-Float Certificate CI](https://github.com/lluiseriksson/erdos128-matching-intersection/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/erdos128-matching-intersection/actions/workflows/ci.yml)

**First unconditional bound strictly below $\frac{1}{40} = 0.0250$ on Erdős's 1975 Sparse-Half Conjecture (Erdős Problem #128 / \$250 prize / Justin Sun Prize `JSP-000134`):**

> **Theorem (All $n \ge 1$, zero $n_0$ threshold).** Every finite triangle-free graph $G$ on $n \ge 1$ vertices contains an induced subgraph on $\lfloor n/2 \rfloor$ vertices with at most
> $$\frac{31}{1250}\,n^2 \;=\; \frac{248}{10000}\,n^2 \;=\; 0.0248\,n^2 \;<\; \frac{1}{40}\,n^2$$
> edges.

This strictly improves:
- **Alexander Razborov (2022)** (*Sbornik: Mathematics* **213**(1):109–128, $N = 8$): $\beta(G) \le \frac{27}{1024} = 0.0263671875$, by **$\frac{1003}{640000} = 0.0015671875$**, closing **$24.61\%$** ($\frac{1003}{4075}$) of the remaining gap to Erdős's conjectured $\frac{1}{50} = 0.0200$.
- **Lluis Eriksson (2026)** (`ARR-2026-23V2TB4BYA9GZBG2`, 2-seed $N = 8$): $\beta(G) \le \frac{251}{10000} = 0.0251$, by **$\frac{3}{10000} = 0.00030$**, crossing the $\frac{1}{40} = 0.0250$ milestone for the first time.

## New Mathematical Contributions

1. **4-Seed $2K_2$ Matching-Intersection Decomposition Theorem:**
   For any induced $2K_2$ with disjoint non-adjacent edges $e_1 = \{x_0, x_3\}$ and $e_2 = \{x_1, x_2\}$ in any triangle-free graph $G$, the matching-intersection set
   $$U(e_1, e_2) := \bigl(N(x_0) \cup N(x_3)\bigr) \cap \bigl(N(x_1) \cup N(x_2)\bigr)$$
   partitions into four pairwise disjoint independent sets $U_{01}, U_{02}, U_{31}, U_{32}$ whose induced subgraph decomposes into **two completely disconnected bipartite components** $(U_{01} \sqcup U_{32})$ and $(U_{02} \sqcup U_{31})$, giving **two orthogonal independent bipartitions** $(A_1, B_1)$ and $(A_2, B_2)$ (and hence both a $9 \times 9$ $2K_2$-SOS Disjoint-Neighborhood Vise and two orthogonal degree-8 sharpened Vises).
2. **Complete Resolution of the Clebsch Barrier ($\frac{27}{1024} \to \frac{3}{128} \to \frac{1}{64}$ exact):**
   On the Clebsch graph $\mathrm{srg}(16, 5, 0, 2)$, Razborov's 1-edge method stalls at $\frac{27}{1024} = 0.026367$ and the 2-seed $E_2$ union $N(x_1) \cup N(x_2)$ stalls at $\frac{3}{128} = 0.0234375$. For **every** induced $2K_2$ in Clebsch, $U(e_1, e_2)$ is **identically balanced** ($|U(e_1, e_2)| = 8 = n/2$, $s = 0$) and spans exactly $4$ edges on each side, achieving the **exact true sparse-half optimum $\beta(\mathrm{Clebsch}) = \frac{1}{64} = 0.015625$** (locally recovering the even-parity Hamming max-cut). On the Petersen graph, $U(e_1, e_2)$ is an independent set of size $4$ ($r_U = 0$) for every induced $2K_2$.
3. **Generalized Asymmetric Diamond & Fractional Universal Partition Theorem with Mantel–Bipartite Sharpening:**
   Extends the Universal Partition Theorem to arbitrary continuous fractional vertex weightings $w : V \to [0, 1]$ and the full feasibility diamond $|\delta| + |\kappa| \le \frac{1}{2}$ ($\alpha = \frac{1}{2} + \delta$). Whenever $U = A \sqcup B$ is bipartite ($a, b \le \frac{1}{2}$), extreme-point filling proves $2u\beta \le (1-u)r_U$ on $u \ge \frac{1}{2}$, hence $2\beta(1 - 2s + 2s^2) \le r_U$ on $s \le 0$; combined with Mantel's theorem $\rho \le \frac{1}{2}$, this strictly shrinks the AM-GM penalty by $\theta(\lambda) = \frac{1/2 - 8\beta}{1/2 - 8\beta + 2 w_0 \beta \lambda} < 1$ with zero increase in flag-algebra degree.
4. **Empirical $N = 8$ Seeded Universal-Partition Saturation Analysis:**
   Exhaustive Boolean subset enumeration ($36{,}031$ subsets) and $15$-restart L-BFGS-B local continuous optimization over all 3- and 4-seed types on the archived tight boundary dual pseudographon $d^*_8$ (`certificates/d_star_n8_tight.json`, $\beta_{\mathrm{sdp}} = 0.024813$, $\rho = 0.293074$) yields an empirical floor of $0.024758$ on a near-regular Petersen/Clebsch hybrid obstruction (reproduced standalone in ~9s by [`solver/saturation_scan_n8.py`](solver/saturation_scan_n8.py)).

## Verification Architecture

| Artifact | Scope & Guarantee | Result |
|---|---|---|
| [`certificates/erdos128_n8_31_1250.json`](certificates/erdos128_n8_31_1250.json) | $N=8$ ($410$ TF graphs), $48$ SOS blocks ($1{,}690$ squares) + $185$ rooted SOS squares, scale $D = 10^6$, SHA-256 `00e13a13...fb2659` | $\beta \le \frac{31}{1250} = 0.0248$, $\max_H \mathcal{L}(H) \le -2.814 \times 10^{-4}$ |
| [`verify/verify_zero_float.py`](verify/verify_zero_float.py) | Self-audited pure Python stdlib (`ZERO_FLOAT_AST_CLEAN`, 0 floats, `int`/`Fraction` only, constructive $Q = V^\top V$, independent 2-neighborhood bipartiteness audit) | **410/410 strictly negative (~15s)** |
| [`verify/verify_cross_and_graphons.py`](verify/verify_cross_and_graphons.py) | OEIS `A006785(1..8)` + Graph Atlas ($N=7$) + VF2 pairwise non-isomorphism ($410$ graphs) + extremal graphon soundness ($C_5$, Petersen, Clebsch) + bit-for-bit exact `Fraction` unlabeling identity on $C_5$ and truly asymmetric `Asym_7v` (`|Aut|=1`, 41/48 SOS blocks) | **Exact diff = 0 on all audits** |
| [`Erdos128Matching.lean`](Erdos128Matching.lean) | Standalone Lean `4.36.0` (zero Mathlib, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms only via [`CheckAxioms.lean`](CheckAxioms.lean)) | **23/23 theorems green (~7s)** |
| [`solver/saturation_scan_n8.py`](solver/saturation_scan_n8.py) | Standalone exhaustive Boolean ($36{,}031$ subsets) + 15-restart L-BFGS-B empirical saturation scan on [`certificates/d_star_n8_tight.json`](certificates/d_star_n8_tight.json) | **Floor 0.024758 (~9s)** |

## Quick Reproduction

```bash
# 1. Pure-stdlib AST-audited zero-float verification of the N=8 31/1250 certificate (~15s)
python3 verify/verify_zero_float.py

# 2. Independent Atlas/VF2, extremal graphon soundness & bit-for-bit unlabeling identity audit
python3 verify/verify_cross_and_graphons.py

# 3. Standalone Lean 4.36.0 verification (-DwarningAsError=true) & axiom audit (23 theorems)
lake env lean -DwarningAsError=true Erdos128Matching.lean
lake build && lake env lean CheckAxioms.lean

# 4. Standalone empirical N=8 saturation scan on archived d*_8 (~9s)
python3 solver/saturation_scan_n8.py
```

## Attribution & License

- Author: **Lluis Eriksson**, Independent Researcher, Östersund, Sweden (`editor@airr.science`).
- Code & Lean formalization: **MIT License** (see [`LICENSE`](LICENSE)).
- Companion manuscript (2-seed $N=8$ bound $\frac{251}{10000}$ and Lean 4 formalization of the blow-up & exact pipage rounding reduction): `ARR-2026-23V2TB4BYA9GZBG2` ([`lluiseriksson/erdos-128-sparse-halves`](https://github.com/lluiseriksson/erdos-128-sparse-halves)).
