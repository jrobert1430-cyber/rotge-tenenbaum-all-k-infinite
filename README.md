# Uniqueness of Minimum-Surface Integral Boxes Fails Infinitely Often in Every Dimension $k \ge 3$

[![GitHub Pages](https://img.shields.io/badge/GitHub%20Pages-Live%20Report-38bdf8?style=flat-square&logo=github)](https://jrobert1430-cyber.github.io/rotge-tenenbaum-all-k-infinite/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0%20(Zero%20Mathlib)-4ade80?style=flat-square)](RotgeTenenbaumAllKInfinite.lean)
[![Verification](https://img.shields.io/badge/Axioms-Standard%20Only-a78bfa?style=flat-square)](#assumptions-verification--how-to-challenge--reproduce)
[![License: MIT](https://img.shields.io/badge/License-MIT-94a3b8?style=flat-square)](LICENSE)

Standalone, zero-dependency Lean 4.36.0 kernel-verified resolution of the higher-dimensional and infinitude questions arising from **J. Rotgé & G. Tenenbaum**, *On integral boxes of minimal surface* ([arXiv:2602.02349](https://arxiv.org/abs/2602.02349), *Journal of Number Theory* 289, 2026, 85–95) and `Arxiv.«2602.02349».minimum_surface_box_unique`.

> [!IMPORTANT]
> **Plain-English Bottom Line:** For 2D integral rectangles ($k = 2$), the minimum-perimeter integer box of any given area $n$ is unique. In every dimension $k \ge 3$, uniqueness fails **infinitely often**: we construct an explicit primitive counterexample volume $N_k = p_0^{k-3} n_0$ for every $k \ge 3$, lift any counterexample to infinitely many volumes $q^k N_k$ via Euclid's prime-power scaling, and prove the entire construction from scratch in **1,770 lines of zero-Mathlib Lean 4.36.0** with zero `sorry`, zero `native_decide`, and only standard axioms (`[propext, Classical.choice, Quot.sound]`).

![Overview of the all-k counterexample and prime-power infinitude proof](figures/overview.svg)

---

## Main Theorems (`RotgeTenenbaumAllKInfinite.lean`)

All results are formalized in standalone Lean 4.36.0 (`Init`/`Std` only — **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`):

1. **`main_all_dimensions`** (`∀ k ≥ 3, ¬ UniqueMinBoxInDim k`):
   For **every** dimension $k \ge 3$, let

   $$n_0 = 3 \cdot 19 \cdot 71 \cdot 109 \cdot 131 \cdot 457 \cdot 661 \cdot 3541^2 = 218{,}877{,}193{,}308{,}559{,}788{,}381, \qquad p_0 = 6{,}026{,}543.$$

   Then volume $N_k = p_0^{k-3} \cdot n_0$ admits two distinct sorted global minimum-surface integral $k$-boxes:

   $$C_1(k) = (4{,}776{,}809,\; \underbrace{p_0, \dots, p_0}_{k-3},\; 6{,}525{,}503,\; 7{,}021{,}803),$$

   $$C_2(k) = (4{,}854{,}711,\; \underbrace{p_0, \dots, p_0}_{k-3},\; 6{,}147{,}961,\; 7{,}333{,}411),$$

   with common exact global minimum half-surface area $p_0^{k-4}(p_0 S_3 + (k-3) n_0)$ for $k \ge 4$ (and $S_3 = 110{,}533{,}689{,}768{,}463$ for $k = 3$).

2. **`counterexample_k4`**:
   Explicit first dimension $k = 4$ counterexample:

   $$N_4 = 1{,}319{,}072{,}817{,}193{,}347{,}832{,}748{,}996{,}883$$

   with two distinct sorted minimal 4-boxes $(4776809, 6026543, 6525503, 7021803)$ and $(4854711, 6026543, 6147961, 7333411)$ achieving the global minimum half-surface area $S_4 = 885{,}013{,}227{,}646{,}862{,}101{,}790$.

3. **`prime_power_minimizer_lift`**:
   For **any** dimension $k \ge 2$, any volume $n$ with a global minimal $k$-box $d_1$, and **any** prime $q > \operatorname{halfSurface}(d_1)$, the scaled box $q \cdot d_1$ is a global minimum-surface $k$-box of volume $q^k n$.

4. **`rotge_tenenbaum_infinitely_many_all_k`**:
   For **every** dimension $k \ge 3$ and **every** threshold $M \in \mathbb{N}$, there exists a volume $n \ge M$ admitting two distinct sorted global minimum-surface integral $k$-boxes (combining `main_all_dimensions`, `prime_power_minimizer_lift`, and Euclid's infinitude of primes).

---

## Proof Overview

- **Base Case ($k = 3$):** Pure-kernel divisor enumeration over the $384$ divisors of $n_0$ (`checkAllBoxes3_true`) proves every positive integer triple $(x, y, z)$ with $xyz = n_0$ satisfies $xy + yz + zx \ge S_3$, attained equally by $B_1 = (4776809, 6525503, 7021803)$ and $B_2 = (4854711, 6147961, 7333411)$ (arising from the $3 \times 3$ refinement matrix $M_0$, with $2{,}188$ total sorted $3$-boxes and runner-up gap $+1{,}977{,}732{,}945{,}768$ / $+1.79\%$).
- **Arbitrary-Dimension Lifting ($k = t + 3 \ge 4$):** Factor any admissible $k$-box $D$ of volume $p_0^t n_0$ as $D_i = p_0^{e_i} d_i$ with $p_0 \nmid d_i$, so $\sum e_i = t$ and $\prod d_i = n_0$. Partitioning by $e_i = 0, 1, \ge 2$ forces $m_0 = |\{i : e_i = 0\}| \ge 3$:
  - **$m_0 = 3$, $r_1 = 0$:** All $t$ edges with $e_i = 1$ equal $p_0$, reducing directly to the $k = 3$ kernel bound.
  - **$m_0 = 3$, $1 \le r_1 \le 9$:** Since $\Omega(n_0) = 9$ and $n_0$ is odd, $\prod_{e_i = 1} d_i \ge 3^{r_1}$; a pure-`Nat` 3-variable AM-GM inequality (`am_gm_3`) proves $(p_0 S_3 + r_1 n_0)^3 \le 27 p_0^3 3^{r_1} n_0^2 \le (p_0 \sum_{e_i = 0} n_0 / d_i)^3$ (verified margins $1.2253\times$ at $r_1 = 1$ up to $304.2352\times$ at $r_1 = 9$).
  - **$4 \le m_0 \le 9$:** $\min_{e_i = 0} d_i \le \lfloor n_0^{1/4} \rfloor = 121{,}632$, so a single $e_i = 0$ face area dominates $p_0 S_3 + 21 n_0$ (margin $2.0607\times$).
  - **$m_0 \ge 10$:** Since $\Omega(n_0) = 9$, at least $m_0 - 9$ entries with $e_i = 0$ equal $1$, immediately dominating $p_0 S_3 + (2(m_0 - 3) + 9) n_0$ (boundary at $m_0 = 10$: $27 < p_0 = 6{,}026{,}543$).
- **Infinitely Many Volumes:** For any prime $q > \operatorname{halfSurface}(d_1)$, we have $q \nmid n$. In any factorization of $q^k n$ into $k$ positive integers, either every edge gets one factor of $q$ (reducing to minimality of $d_1$) or some edge has $v_q = 0$, giving a single face area $\ge q^k > q^{k-1} \operatorname{halfSurface}(d_1)$.

---

## Repository Contents

| Path | Purpose |
| :--- | :--- |
| [`RotgeTenenbaumAllKInfinite.lean`](RotgeTenenbaumAllKInfinite.lean) | Standalone 1,770-line Lean 4.36.0 proof (`main_all_dimensions`, `counterexample_k4`, `prime_power_minimizer_lift`, `rotge_tenenbaum_infinitely_many_all_k`). |
| [`verify.py`](verify.py) | Zero-dependency Python verifier checking primality, exhaustive $k=3$ ($2{,}188$ boxes) & $k=4$ ($27{,}563$ boxes) ties, Case 1b/2a/2b inequalities, $k=3\dots 12$ formulas, and prime-power scaling at $q = 110{,}533{,}689{,}768{,}473$. |
| [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf) | 13-page manuscript and BibTeX bibliography ([`paper/references.bib`](paper/references.bib)). |
| [`audit/BLIND_CRITIC_AUDIT.md`](audit/BLIND_CRITIC_AUDIT.md) | Independent adversarial audit verifying definition equivalence, strictness, and proof soundness (`SIGN-OFF`, `0` P0 blockers). |
| [`audit/MANUSCRIPT_QA_SIGNOFF.md`](audit/MANUSCRIPT_QA_SIGNOFF.md) | Dual-critic QA signoff on `paper/main.tex` & `paper/main.pdf` (`PASS`). |
| [`audit/CITATION_AUDIT.md`](audit/CITATION_AUDIT.md) | CrossRef / OpenAlex metadata verification (`12 / 12` references verified). |
| [`docs/index.html`](docs/index.html) | Live GitHub Pages summary report and interactive overview. |

---

## Assumptions, Verification & How to Challenge / Reproduce

### Reproduction Commands

```bash
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean RotgeTenenbaumAllKInfinite.lean
python3 verify.py
```

Expected Lean output (~3.6s, `RC=0`, `0` errors, `0` warnings):

```text
'RotgeTenenbaumAllKInfinite.main_all_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]
'RotgeTenenbaumAllKInfinite.counterexample_k4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RotgeTenenbaumAllKInfinite.rotge_tenenbaum_infinitely_many_all_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Expected `verify.py` output:

```text
[PASS] k=3 exhaustive check: n0=218877193308559788381, exact 2 minimizers at S3=110533689768463
[PASS] k=4 exhaustive check (27563 sorted 4-boxes): N4=1319072817193347832748996883, exact 2 minimizers at S4=885013227646862101790
[PASS] Case 1b (r=1..9), Case 2a (d_min <= 121632), Case 2b arithmetic verified
[PASS] Explicit k=3..12 families verified (sorted, distinct, equal volume & half-surface)
[PASS] Prime-power lift verified at next prime q=110533689768473 > S3
```

### Audit & Challenge Hooks

- **Forbidden-token / trust-base check:** Scan `RotgeTenenbaumAllKInfinite.lean` to confirm zero executable occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or `partial`:
  ```bash
  rg -n '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b' RotgeTenenbaumAllKInfinite.lean
  ```
- **Definition equivalence (`UniqueMinBoxInDim` vs. Rotgé–Tenenbaum):** `IsAdmissible n k d` requires `d.length = k`, `∀ x ∈ d, 0 < x`, `d.Pairwise (· ≤ ·)`, and `d.prod = n`, while `halfSurfaceExact_eq_halfSurfaceDiv` proves `halfSurfaceExact d = ∑ x ∈ d, d.prod / x` for positive `d`. Thus `¬ UniqueMinBoxInDim k` strictly refutes uniqueness without relying on separate existence boilerplate.
- **Exact scope boundaries (what is proved vs. open):**
  1. **Homothetic vs. primitive infinitude:** `N_k = p_0^{k-3} n_0` gives one explicit **primitive** ($\gcd = 1$) counterexample in every dimension $k \ge 3$, while `rotge_tenenbaum_infinitely_many_all_k` produces infinitely many distinct counterexample volumes $q^k N_k$ via **homothety** (scaling both minimal boxes by prime $q > \operatorname{halfSurface}(C_1(k-3))$). Constructing infinitely many *primitive* (non-homothetic) counterexamples in each $k \ge 3$ remains open.
  2. **Multiplicity (`≥ 2` vs. `= 2`):** The Lean theorems prove existence of *at least two* distinct global minimizers (`d₁ ≠ d₂`), which is sufficient to refute uniqueness. Exact multiplicity `= 2` follows from strict inequality in every non-Case-1a branch and Case B of `prime_power_minimizer_lift`, and is checked exhaustively in `verify.py` for $k = 3$ and $k = 4$.
  3. **Smallest $k=3$ volume:** $n_0$ is chosen for clean all-$k$ lifting ($n_0$ odd, $\Omega(n_0) = 9$, $p_0 = 6{,}026{,}543$), not minimality of volume.
