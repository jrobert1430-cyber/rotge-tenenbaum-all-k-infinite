# Uniqueness of Minimum-Surface Integral Boxes Fails Infinitely Often in Every Dimension $k \ge 3$

Standalone, zero-dependency Lean 4.36.0 kernel-verified resolution of the higher-dimensional and infinitude questions arising from **J. Rotgé & G. Tenenbaum**, *On integral boxes of minimal surface* ([arXiv:2602.02349](https://arxiv.org/abs/2602.02349), *Journal of Number Theory* 289, 2026) and `Arxiv.«2602.02349».minimum_surface_box_unique`.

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

## Proof Overview

- **Base Case ($k = 3$):** Pure-kernel divisor enumeration over the $384$ divisors of $n_0$ (`checkAllBoxes3_true`) proves every positive integer triple $(x, y, z)$ with $xyz = n_0$ satisfies $xy + yz + zx \ge S_3$, attained equally by $B_1$ and $B_2$.
- **Arbitrary-Dimension Lifting ($k = t + 3 \ge 4$):** Factor any admissible $k$-box $D$ of volume $p_0^t n_0$ as $D_i = p_0^{e_i} d_i$ with $p_0 \nmid d_i$, so $\sum e_i = t$ and $\prod d_i = n_0$. Partitioning by $e_i = 0, 1, \ge 2$ forces $m_0 = |\{i : e_i = 0\}| \ge 3$:
  - **$m_0 = 3$, $r_1 = 0$:** All $t$ edges with $e_i = 1$ equal $p_0$, reducing directly to the $k = 3$ kernel bound.
  - **$m_0 = 3$, $1 \le r_1 \le 9$:** Since $\Omega(n_0) = 9$ and $n_0$ is odd, $\prod_{e_i = 1} d_i \ge 3^{r_1}$; a pure-`Nat` 3-variable AM-GM inequality (`am_gm_3`) proves $(p_0 S_3 + r_1 n_0)^3 \le 27 p_0^3 3^{r_1} n_0^2 \le (p_0 \sum_{e_i = 0} n_0 / d_i)^3$.
  - **$4 \le m_0 \le 9$:** $\min_{e_i = 0} d_i \le \lfloor n_0^{1/4} \rfloor = 121{,}632$, so a single $e_i = 0$ face area dominates $p_0 S_3 + 21 n_0$.
  - **$m_0 \ge 10$:** Since $\Omega(n_0) = 9$, at least $m_0 - 9$ entries with $e_i = 0$ equal $1$, immediately dominating $p_0 S_3 + (2(m_0 - 3) + 9) n_0$.
- **Infinitely Many Volumes:** For any prime $q > \operatorname{halfSurface}(d_1)$, we have $q \nmid n$. In any factorization of $q^k n$ into $k$ positive integers, either every edge gets one factor of $q$ (reducing to minimality of $d_1$) or some edge has $v_q = 0$, giving a single face area $\ge q^k > q^{k-1} \operatorname{halfSurface}(d_1)$.

## Verification

```bash
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean RotgeTenenbaumAllKInfinite.lean
python3 verify.py
```

Expected Lean output (~3.6s, `RC=0`, `0` errors, `0` warnings):
```
'RotgeTenenbaumAllKInfinite.main_all_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]
'RotgeTenenbaumAllKInfinite.counterexample_k4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RotgeTenenbaumAllKInfinite.rotge_tenenbaum_infinitely_many_all_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
