# Alpöge B.6 Adversarial Blind Critic Audit — DOI-83 (Rotgé & Tenenbaum Integral Box Counterexamples & All-Dimension Infinitude)

**Audit Date:** 2026-12-11  
**Auditor Role:** Independent Adversarial Blind Critic (read-only over all target artifacts)  
**Target Repositories Audited:**
- [`/home/jrob1/projects/rotge-tenenbaum-all-k-infinite/`](file:///home/jrob1/projects/rotge-tenenbaum-all-k-infinite/) (`RotgeTenenbaumAllKInfinite.lean`, `verify.py`, `README.md`)
- [`/home/jrob1/projects/rotge-tenenbaum-record-278b/`](file:///home/jrob1/projects/rotge-tenenbaum-record-278b/) (`RotgeTenenbaumRecord278B.lean`, `verify.py`, `README.md`)
- [`/home/jrob1/projects/rotge-tenenbaum-disproof/`](file:///home/jrob1/projects/rotge-tenenbaum-disproof/) (`RotgeTenenbaumDisproof.lean`, `README.md` — DOI-59 baseline comparison)

---

## 1. Executive Verdict

- **Verdict:** **`SIGN-OFF`** *(Formal Lean 4.36.0 proofs and independent Python verifications are mathematically sound, non-vacuous, and definitionally faithful; manuscript drafting should observe the P1/P2 editorial and scope guardrails in Section 5.)*
- **`first_unjustified_step`:** `"none — formally verified"`
- **P0 Blockers:** `0`
- **P1 Scope / Exposition Guardrails (for JNT manuscript):** `3`
- **P2 Minor Hygiene / Citation Items:** `3`

---

## 2. Kernel & Independent Verifier Receipts

All four verification commands were executed freshly under `timeout 60s` (`2026-12-11`, combined wall time `11s`), together with a forbidden-token scan over both Lean files:

| Check | Exact Command | Exit Code | Key Output / Axioms |
| :--- | :--- | :---: | :--- |
| **Lean 4.36.0 (`AllKInfinite`)** | `timeout 60s env ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean /home/jrob1/projects/rotge-tenenbaum-all-k-infinite/RotgeTenenbaumAllKInfinite.lean` | `0` | `main_all_dimensions`, `counterexample_k4`, `rotge_tenenbaum_infinitely_many_all_k` all depend strictly on `[propext, Classical.choice, Quot.sound]`; `0` errors, `0` warnings. |
| **Lean 4.36.0 (`Record278B`)** | `timeout 60s env ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean /home/jrob1/projects/rotge-tenenbaum-record-278b/RotgeTenenbaumRecord278B.lean` | `0` | `disproof_rotge_tenenbaum_k3_record`, `disproof_rotge_tenenbaum_k4_record` both depend strictly on `[propext, Classical.choice, Quot.sound]`; `0` errors, `0` warnings. |
| **Python Verifier (`AllKInfinite`)** | `timeout 60s python3 /home/jrob1/projects/rotge-tenenbaum-all-k-infinite/verify.py` | `0` | `[PASS]` $k=3$ exhaustive ($n_0$, exact 2 minimizers at $S_3$), $k=4$ exhaustive ($27{,}563$ boxes, $N_4$, exact 2 minimizers at $S_4$), Case 1b ($r=1..9$), Case 2a, Case 2b, $k=3..12$ formula, prime-power lift at $q = 110{,}533{,}689{,}768{,}473$. |
| **Python Verifier (`Record278B`)** | `timeout 60s python3 /home/jrob1/projects/rotge-tenenbaum-record-278b/verify.py` | `0` | `[PASS]` $k=3$ ($N_3 = 278{,}129{,}550{,}930$, $576$ divisors, $4{,}376$ boxes, $S_3 = 128{,}799{,}341$, exact 2 mins); $k=4$ ($N_4 = 1{,}813{,}682{,}801{,}614{,}530$, $1{,}152$ divisors, $68{,}779$ boxes, $S_4 = 1{,}118{,}030{,}053{,}591$, exact 2 mins). |
| **Forbidden Token Scan** | `rg -n '\b(sorry\|admit\|axiom\|native_decide\|unsafe\|implemented_by\|extern\|partial)\b' ...` | `0` | Matches occur **only inside header doc-comments** (`RotgeTenenbaumAllKInfinite.lean:8`, `RotgeTenenbaumRecord278B.lean:17`). Zero occurrences in code. |

---

## 3. Definition Equivalence Audit

| Concept | Rotgé & Tenenbaum (2026, JNT 289 / arXiv:2602.02349) | `formal-conjectures` (`minimum_surface_box_unique`) | `RotgeTenenbaumAllKInfinite.lean` | `RotgeTenenbaumRecord278B.lean` | Audit Status |
| :--- | :--- | :--- | :--- | :--- | :---: |
| **Integral $k$-box of volume $n$** | Positive integers $1 \le d_1 \le \dots \le d_k$ with $\prod_{i=1}^k d_i = n$ (unordered multiset up to permutation). | `SideTuple n k`: sorted $k$-tuple of positive integers multiplying to $n$. | `IsAdmissible n k d`: `d.length = k ∧ (∀ x ∈ d, 0 < x) ∧ d.Pairwise (· ≤ ·) ∧ d.prod = n` (`L43-44`). | `IsAdmissible3`/`4`: explicit `0 < a ∧ a ≤ b ∧ ... ∧ prod = n` (`L29-30`, `L45-46`). | **Exact match.** Bijection between unordered positive multisets and `Pairwise (· ≤ ·)` lists. |
| **Objective function** | Surface area $2\sum_{i=1}^k \prod_{j \ne i} d_j = 2n \sum_{i=1}^k d_i^{-1}$, or equivalently $\sum_{i=1}^k d_i^{-1}$. | Half-surface area `halfSurfaceArea` ($\sum_{i=1}^k n/d_i$). | `halfSurfaceExact` (`L34-36`), formally proved equal to `halfSurfaceDiv` = $\sum_{x \in d} (d.\mathrm{prod}/x)$ for positive `d` (`halfSurfaceExact_eq_halfSurfaceDiv`, `L80-98`). | `halfSurface3` = $ab+bc+ca$ (`L27`); `halfSurface4` = $abc+abd+acd+bcd$ (`L42-43`). | **Exact match.** Scaling by $2 > 0$ or $1/n > 0$ preserves minimizers identically for fixed $n \ge 1$. |
| **Minimizer predicate** | Box attaining minimum surface area among all integral $k$-boxes of volume $n$. | `IsMinimizer d` over `SideTuple n k`. | `IsMinimizer n k d`: `IsAdmissible n k d ∧ ∀ e, IsAdmissible n k e → halfSurfaceExact d ≤ halfSurfaceExact e` (`L47-49`). | `IsMinimizer3`/`4` over all admissible 3-/4-tuples (`L32-34`, `L48-50`). | **Exact match.** |
| **Uniqueness statement** | Open question: is the minimal-surface $k$-box unique for every $n \ge 1, k \ge 2$? | `∀ n ≥ 1, ∀ k ≥ 2, ∃! d : SideTuple n k, IsMinimizer d`. | `UniqueMinBoxInDim k`: `∀ n ≥ 1, ∀ d₁ d₂, IsMinimizer n k d₁ → IsMinimizer n k d₂ → d₁ = d₂` (`L52-54`). | `UniqueMinBox3`/`4` (`L36-40`, `L52-56`). | **Strictly stronger disproof.** Refuting uniqueness (`¬ UniqueMinBoxInDim k`) implies `¬ ∃!` without relying on existence. |
| **Edge case $k = 3$ vs $k \ge 4$** | Uniform formula $\sum_{i=1}^k n/d_i$. | Uniform for $k \ge 2$. | `C1 t` / `C2 t` split cleanly on `t = 0` ($k=3$, `S3`) vs `t ≥ 1` ($k \ge 4$, `p0^(t-1) * (p0 * S3 + t * n0)`). `halfSurface_C_eq` explicitly requires `(ht : 1 ≤ t)` (`L1329`), avoiding `Nat` subtraction underflow `0 - 1 = 0`. | Dedicated $k=3$ and $k=4$ definitions. | **Sound — no Nat subtraction bug.** |
| **Edge case $k = 2$ in prime-power lift** | Unique for $k = 2$ via middle divisors $(\rho_1(n), \rho_2(n))$. | Included in $k \ge 2$. | `prime_not_dvd_of_gt_halfSurface` (`L1454`) and `prime_power_minimizer_lift` (`L1640`) explicitly require `(hk : 2 ≤ k)`. Sharp: fails at $k=1$ (`halfSurfaceExact [n] = 1`). | N/A. | **Sharp and exact.** |

---

## 4. Failure-Mode-Sharded Proof Audit

### 4.1 Base Cases & $3 \times 3$ Refinement-Matrix Construction
Both $k=3$ counterexamples arise from a $3 \times 3$ positive-integer refinement matrix $M = (m_{ij})$ whose row products $a_i = \prod_{j=1}^3 m_{ij}$ and column products $b_j = \prod_{i=1}^3 m_{ij}$ satisfy $\prod_{i=1}^3 a_i = \prod_{j=1}^3 b_j = n$ and the equal reciprocal-sum identity
$$\frac{1}{a_1} + \frac{1}{a_2} + \frac{1}{a_3} = \frac{1}{b_1} + \frac{1}{b_2} + \frac{1}{b_3} = \frac{S_3}{n},$$
while keeping all six edge lengths tightly clustered near $n^{1/3}$ so that no recombined divisor triple achieves a smaller surface area:

1. **All-$k$ Base Volume $n_0$ (DOI-59 / `RotgeTenenbaumAllKInfinite.lean`):**
   $$M_0 = \begin{pmatrix} 3541 & 71 & 19 \\ 457 & 131 & 109 \\ 3 & 661 & 3541 \end{pmatrix}$$
   - Row products: $(4{,}776{,}809,\; 6{,}525{,}503,\; 7{,}021{,}803)$ (sorted).
   - Column products: $(4{,}854{,}711,\; 6{,}147{,}961,\; 7{,}333{,}411)$ (sorted).
   - Product: $n_0 = 3 \cdot 19 \cdot 71 \cdot 109 \cdot 131 \cdot 457 \cdot 661 \cdot 3541^2 = 218{,}877{,}193{,}308{,}559{,}788{,}381$ ($\tau(n_0) = 384$, $\Omega(n_0) = 9$, odd).
   - Common half-surface: $S_3 = 110{,}533{,}689{,}768{,}463$; reduced reciprocal sum $\frac{31{,}215{,}388{,}243}{61{,}812{,}254{,}535{,}035{,}241}$ ($\gcd(S_3, n_0) = 3541$).
   - Note: because $3541^2 \mid n_0$ appears at entries $(1,1)$ and $(3,3)$, taking naive pairwise $\gcd(a_i, b_j)$ overcounts $3541$; the true refinement matrix is $M_0$ above (verified in Python).
   - **Kernel check:** `checkAllBoxes3_true` (`L513`) checks all pairs $(x,y) \in \text{smallDivsX} \times \text{smallDivsY}$ ($x^3 \le n_0, y^2 \le n_0$) with $x \le y \le n_0/(xy)$, and `dvd_n0_mem_allDivsN0` (`L490`) proves completeness of `allDivsN0` from kernel-verified primality certificates (`p3_prime`..`p3541_prime`). All 6 permutations handled in `lower_bound_boxes3_any` (`L542-568`).

2. **Record $k=3$ Volume $N_3$ (`RotgeTenenbaumRecord278B.lean`):**
   $$M_{\mathrm{rec}} = \begin{pmatrix} 101 & 11 & 5 \\ 2 & 101 & 37 \\ 29 & 7 & 33 \end{pmatrix}$$
   - Row products: $(5555, 7474, 6699) \xrightarrow{\text{sort}} (5555, 6699, 7474)$.
   - Column products: $(5858, 7777, 6105) \xrightarrow{\text{sort}} (5858, 6105, 7777)$.
   - Product: $N_3 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11^2 \cdot 29 \cdot 37 \cdot 101^2 = 278{,}129{,}550{,}930$ ($\tau(N_3) = 576$, $\Omega(N_3) = 10$, even).
   - Common half-surface: $\mathrm{HS}_3 = 128{,}799{,}341$; reduced reciprocal sum $\frac{115{,}931}{250{,}341{,}630}$ ($\gcd(\mathrm{HS}_3, N_3) = 1111 = 11 \cdot 101$).
   - **Record $k=4$ Lift $N_4^{\mathrm{rec}} = 6521 \cdot N_3 = 1{,}813{,}682{,}801{,}614{,}530$:**
     - Prime $p = 6521 \approx N_3^{1/3} \approx 6527.53$ ($p \nmid N_3$, since $N_3 \bmod 6521 = 6286$).
     - In `lower_bound_all_boxes4` (`L483-572`), Euclid's lemma forces $6521$ to divide one of the four edges, writing that edge as $6521 m$ with $abcm = N_3$.
     - `lower_bound_4_with_prime_factor` (`L425-481`) splits on $m = 1$ (reduces to `lower_bound_unsorted3`), $m = 2$ (AM-GM on $(ab,bc,ca)$ gives $S \ge \lceil (27 (N_3/2)^2)^{1/3}\rceil = 80{,}525{,}362$; Lean uses the sufficient threshold $S \ge 75{,}062{,}513$ giving $N_3/2 + 2\cdot 6521 \cdot 75{,}062{,}513 = \mathrm{HS}_4 + 16{,}420$), and $m \ge 3$ (AM-GM gives $mS \ge \lceil (81 N_3^2)^{1/3}\rceil = 184{,}356{,}750$; Lean uses the sufficient threshold $mS \ge 171{,}450{,}706$ giving $6521 \cdot 171{,}450{,}706 = \mathrm{HS}_4 + 235$). True AM-GM headroom is $\approx 7.3\%$–$7.5\%$ in both branches.

### 4.2 Arbitrary-Dimension Lifting Theorem (`main_all_dimensions`, $N_k = p_0^{k-3} n_0$, all $k \ge 3$)
Setting $t = k - 3 \ge 1$ and $p_0 = 6{,}026{,}543$ (prime, `p0_prime` with `hb = 1227`, $2455^2 = 6{,}027{,}025 \ge p_0$; $p_0 \nmid n_0$; $B_{1a}, B_{2a} < p_0 < B_{2b}, B_{1b}$):
- Any admissible $k$-box $D$ of volume $p_0^t n_0$ factors uniquely as $D_i = p_0^{e_i} d_i$ with $p_0 \nmid d_i$, $\sum e_i = t$, $\prod d_i = n_0$ (`factor_list_prime`, `prime_pow_mul_inj`).
- Partitioning indices into $L_0$ ($e_i = 0$, size $m_0$), $L_1$ ($e_i = 1$, size $m_1$), $L_2$ ($e_i \ge 2$, size $m_2$) yields $m_0 + m_1 + m_2 = t + 3$ and $m_1 + 2 m_2 \le t$, hence:
  $$m_0 \ge 3 + m_2 \ge 3, \qquad t \le m_1 + 2(m_0 - 3).$$
- Dropping $L_2$ contributions gives `halfSurface_lower_from_L0_L1` (`L959-1018`):
  $$\mathrm{HS}(D) \ge p_0^{t-1} \left(p_0 \sum_{d \in D_0} \frac{n_0}{d} + \sum_{d \in D_1} \frac{n_0}{d}\right).$$
- Let $r_1 = |\{d \in D_1 : d > 1\}|$ and $c_1 = |\{d \in D_1 : d = 1\}| = m_1 - r_1$. By `count_gt_one_le_9` ($\Omega(n_0) = 9$), $r_1 \le 9$, and $\sum_{D_1} n_0/d \ge c_1 n_0$.
- **All 4 cases independently verified in Python (and every non-1a inequality is STRICT):**
  1. **Case 1a ($m_0 = 3$, $r_1 = 0$):** $m_2 = 0$, $c_1 = m_1 = t$, $\prod D_1 = 1$, so $D_0 = [d_1, d_2, d_3]$ satisfies $d_1 d_2 d_3 = n_0$. By `lower_bound_boxes3_any`, $\sum_{D_0} n_0/d \ge S_3$, giving $\ge p_0 S_3 + t n_0$.
  2. **Case 1b ($m_0 = 3$, $1 \le r_1 \le 9$):** $m_2 = 0$, $m_1 = t$, $d_1 d_2 d_3 u = n_0$ where $u = \prod D_1$. Because $n_0$ is **odd** (`odd_dvd_n0_ge_3`), every $d \in D_1$ with $d > 1$ is $\ge 3$, so $u \ge 3^{r_1}$. Writing $X_i = n_0/d_i$, we have $X_1 X_2 X_3 = u n_0^2 \ge 3^{r_1} n_0^2$. Pure-`Nat` 3-variable AM-GM (`am_gm_3`, proved via difference parametrization $b = a+u, c = a+u+v$, `L682-764`) gives $(p_0(X_1+X_2+X_3))^3 \ge 27 p_0^3 \cdot 3^{r_1} n_0^2 > (p_0 S_3 + r_1 n_0)^3$ for all $1 \le r_1 \le 9$:
     - Independently verified RHS/LHS ratios: $r=1$: `1.2253`, $r=2$: `1.8942`, $r=3$: `3.3028`, $r=4$: `6.2590`, $r=5$: `12.6082`, $r=6$: `26.6132`, $r=7$: `58.2870`, $r=8$: `131.5306`, $r=9$: `304.2352`.
     - Monotonicity of $x \mapsto x^3$ (`le_of_pow_three_le`) gives $p_0(X_1+X_2+X_3) > p_0 S_3 + r_1 n_0$; adding $c_1 n_0$ yields $> p_0 S_3 + t n_0$.
  3. **Case 2a ($4 \le m_0 \le 9$):** Since $t \le c_1 + 9 + 2(m_0 - 3) \le c_1 + 21$, it suffices that $p_0 \sum_{D_0} n_0/d \ge p_0 S_3 + 21 n_0$. The smallest element $d_{\min} \in D_0$ satisfies $d_{\min}^4 \le d_{\min}^{m_0} \le \prod D_0 \le n_0 < 121{,}633^4$, so $d_{\min} \le 121{,}632$ (`121632^4 = 218,872,597,347,252,043,776 <= n0 < 218,879,795,298,335,982,721 = 121633^4`). Then $121{,}632 (p_0 S_3 + 21 n_0) < p_0 n_0$ (margin `2.0607×`), giving $p_0(n_0/d_{\min}) > p_0 S_3 + 21 n_0$.
  4. **Case 2b ($m_0 \ge 10$):** By `count_gt_one_le_9`, at most $9$ entries of $D_0$ exceed $1$, so at least $m_0 - 9 \ge 1$ entries equal $1$. Since $p_0 S_3 / n_0 = 3.0434 < 4$, we get $p_0 S_3 + (2(m_0-3)+9) n_0 < (2(m_0-3)+13) n_0 \le 27(m_0-9) n_0 < p_0 (m_0-9) n_0 \le p_0 \sum_{D_0} n_0/d$ (exact boundary at $m_0 = 10$: $2(7)+13 = 27 = 27(1) < 6{,}026{,}543$).

### 4.3 Prime-Power Scaling (`prime_power_minimizer_lift`) & Infinitude (`rotge_tenenbaum_infinitely_many_all_k`)
- **Non-divisibility (`L1454-1505`):** For $k \ge 2$ and any admissible $k$-box $d$ of volume $n$, if a prime $q > \mathrm{HS}(d)$ divided $n$, then $q \mid d_i$ for some $i$; choosing any $j \ne i$ (possible since $k \ge 2$) yields $q \le d_i \le n / d_j \le \mathrm{HS}(d) < q$, contradiction.
- **Lifting (`L1640-1730`):** Any $k$-box $E$ of volume $q^k n$ factors as $E_i = q^{e_i} d_i$ with $\sum_{i=1}^k e_i = k$ and $\prod_{i=1}^k d_i = n$.
  - **Case A ($\forall i, e_i \ge 1$):** Forces $e_i = 1$ for all $i$ (`all_eq_one_of_sum_eq_length`), so $E = q \cdot d$, giving $\mathrm{HS}(E) = q^{k-1} \mathrm{HS}(\mathrm{sort}(d)) \ge q^{k-1} \mathrm{HS}(d_1) = \mathrm{HS}(q \cdot d_1)$.
  - **Case B ($\exists i_0, e_{i_0} = 0$):** Face opposite $E_{i_0} = d_{i_0} \mid n$ has area $q^k (n / d_{i_0}) \ge q^k = q^{k-1} \cdot q > q^{k-1} \mathrm{HS}(d_1) = \mathrm{HS}(q \cdot d_1)$ (**strict inequality**).
- **Infinitude (`L1735-1764`):** For any $k \ge 3$ and $M \in \mathbb{N}$, Euclid's theorem (`exists_prime_gt`) produces prime $q > \max(M, \mathrm{HS}(C_1(k-3)))$. Then $q^k N_k \ge q > M$ (so strictly exceeds $M$ and is $\ge 1$), and $q \cdot C_1(k-3) \ne q \cdot C_2(k-3)$ by `map_mul_inj`.

### 4.4 Does the All-$k$ Lifting Apply to the Record $N_3 = 278{,}129{,}550{,}930$ with $p = 6521$?
- **Honest status:** **ONLY $k = 3$ and $k = 4$ are Lean-proved** for $(N_3, 6521)$ in `RotgeTenenbaumRecord278B.lean`. The arbitrary-$k$ theorem (`main_all_dimensions`) is Lean-proved for $(n_0, p_0)$ in `RotgeTenenbaumAllKInfinite.lean`.
- **Why the exact proof of `lower_bound_Nk_lift` does NOT transfer verbatim to $(N_3, 6521)$:**
  1. $N_3$ is **even** ($v_2(N_3) = 1$), so the naive $2^r$ bound in Case 1b fails at $r = 1, 2, 3$ (ratios `0.829, 0.851, 0.987`).
  2. $\lfloor N_3^{1/4} \rfloor = 726$ is too close to $p = 6521$, so the single-term Case 2a bound $726(6521 \cdot \mathrm{HS}_3 + 24 N_3) \le 6521 N_3$ fails (ratio `0.332`).
- **Mathematical remark (NOT Lean-proved):** Using $v_2(N_3) = 1 \implies \prod D_1 \ge 2 \cdot 3^{r_1 - 1}$ clears Case 1b for $r_1 \ge 2$ (margin $\ge 1.277\times$), retaining $N_3 / u$ at $r_1 = 1$ reduces to the proved $k=4$ bound, and replacing $N_3/d_{\min}$ by 4-to-$m_0$-variable AM-GM $m_0 N_3^{1 - 1/m_0}$ clears $m_0 \ge 4$ (margin $\ge 2.391\times$). **Do NOT claim $6521^{k-3} N_3$ for $k \ge 5$ as a proved theorem in the JNT manuscript unless it is separately formalized/proved.**

---

## 5. P0 / P1 / P2 Findings

### P0 — Critical / Blocking Defects
*None.* Zero soundness flaws, zero definition mismatches, zero axiom leaks, zero arithmetic discrepancies in any proved theorem.

### P1 — Important Scope & Exposition Guardrails for the JNT Manuscript
1. **Homothetic vs. Primitive Infinitude (`rotge_tenenbaum_infinitely_many_all_k`):**
   - The infinite family $n = q^k N_k$ ($q > S_k$ prime) consists of **homothetic** (geometrically similar) pairs of boxes $q \cdot C_1(k-3), q \cdot C_2(k-3)$ with $\gcd = q > 1$.
   - While this rigorously establishes infinitely many distinct counterexample *volumes* $n$ in every dimension $k \ge 3$ (in fact $\gg_k X^{1/k}/\log X$ volumes $\le X$), the base boxes $C_1(k-3), C_2(k-3)$ and record boxes $R_1, R_2$ are **primitive** ($\gcd = 1$).
   - **Action for manuscript:** Explicitly state that `prime_power_minimizer_lift` generates infinitely many counterexample volumes via homothety, note that $N_k = p_0^{k-3} n_0$ gives a primitive counterexample in every dimension $k \ge 3$, and pose the existence of infinitely many *primitive* (or squarefree / non-homothetic) counterexamples in each $k \ge 3$ cleanly as an open problem.
2. **"At Least Two" vs. "Exactly Two" Minimizers:**
   - The Lean theorems prove `IsMinimizer ... d₁ ∧ IsMinimizer ... d₂ ∧ d₁ ≠ d₂` (at least two distinct minimizers), which is all that is needed to refute uniqueness.
   - Exact multiplicity `= 2` is verified exhaustively in `verify.py` for $n_0$ ($k=3$), $N_4$ ($k=4$), $N_3$ ($k=3$), and $N_4^{\mathrm{rec}}$ ($k=4$), and follows mathematically for all $N_k$ ($k \ge 3$) and $q^k N_k$ because every non-Subcase-1a inequality in `lower_bound_Nk_lift` and Case B of `prime_power_minimizer_lift` is **strict** (independently verified in Python).
   - **Action for manuscript:** Distinguish clearly between what is kernel-proved in Lean ("at least two distinct minimizers") and the easy strict-inequality corollary ("in fact, exactly two minimizers").
3. **Clear Boundary on What Is Lean-Verified vs. Open:**
   - Do not claim that $N_3 = 278{,}129{,}550{,}930$ is the *smallest* $k=3$ counterexample (current proven bracket: $10^8 < n_{\min}(3) \le 278{,}129{,}550{,}930$) or that $6521^{k-3} N_3$ is Lean-verified for $k \ge 5$.

### P2 — Minor Hygiene & Citation Items
1. **Unverified External GitHub PR Approximation (`PR #8687`, `3.52 × 10^29`):**
   - `RotgeTenenbaumRecord278B.lean:5` says `1.26 × 10^18 × smaller than PR #8687` (truncated; `3.52e29 / 278129550930 = 1.2656e18`, rounded `1.27 × 10^18`, whereas `README.md:7` writes `1.266 × 10^18`). Moreover, the exact integer from `google-deepmind/formal-conjectures#8687` could not be independently retrieved via web search.
   - **Action for manuscript:** Omit unrefereed GitHub PR volume ratios from the JNT manuscript unless the exact PR integer and authorship are directly verified from GitHub.
2. **Internal Workflow Jargon in Comments:**
   - `RotgeTenenbaumRecord278B.lean:11` refers to `"Hop 2's 1.32 × 10^27"`, and line 5 refers to `"DOI-59"`.
   - **Action for manuscript:** Replace all internal labels (`DOI-59`, `DOI-83`, `Hop 2`) with standard mathematical notation ($n_0$, $N_k$, $N_3$, $N_4^{\mathrm{rec}}$) and proper citations.
3. **Record Ratio Precision:**
   - Exact verified ratios between our own Lean-verified volumes:
     - $n_0 / N_3 = 786{,}961{,}301.22\ldots \approx 7.87 \times 10^8$.
     - $N_4 / N_4^{\mathrm{rec}} = 727{,}289{,}698{,}076.82\ldots \approx 7.27 \times 10^{11}$.

---

## 6. Verified Numerical Constants & Theorem Blueprint for JNT Manuscript

### 6.1 Master Verified Constants Table

| Object | Exact Value | Prime Factorization | $\tau(n)$ | $\Omega(n)$ | Total Sorted $k$-Boxes | Tied Global Minimal Boxes | Global Min Half-Surface | Runner-Up Gap |
| :--- | :--- | :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| **$n_0$ ($k=3$, base)** | $218{,}877{,}193{,}308{,}559{,}788{,}381$ ($21$ digits) | $3 \cdot 19 \cdot 71 \cdot 109 \cdot 131 \cdot 457 \cdot 661 \cdot 3541^2$ | $384$ | $9$ | $2{,}188$ | $(4776809, 6525503, 7021803)$ & $(4854711, 6147961, 7333411)$ | $110{,}533{,}689{,}768{,}463$ ($15$ digits) | $+1{,}977{,}732{,}945{,}768$ ($+1.79\%$) |
| **$N_4 = p_0 n_0$ ($k=4$)** | $1{,}319{,}072{,}817{,}193{,}347{,}832{,}748{,}996{,}883$ ($28$ digits) | $6026543 \cdot n_0$ | $768$ | $10$ | $27{,}563$ | $(4776809, 6026543, 6525503, 7021803)$ & $(4854711, 6026543, 6147961, 7333411)$ | $885{,}013{,}227{,}646{,}862{,}101{,}790$ ($21$ digits) | $+11{,}918{,}892{,}640{,}187{,}520{,}024$ ($+1.35\%$) |
| **$N_k = p_0^{k-3} n_0$ ($k \ge 3$)** | $6026543^{k-3} \cdot n_0$ | $p_0^{k-3} \cdot n_0$ | $384(k-2)$ | $k+6$ | — | $(4776809, p_0^{[k-3]}, 6525503, 7021803)$ & $(4854711, p_0^{[k-3]}, 6147961, 7333411)$ | $S_3$ ($k=3$); $p_0^{k-4}(p_0 S_3 + (k-3)n_0)$ ($k \ge 4$) | Strictly positive ($\forall k \ge 3$) |
| **$N_3$ ($k=3$, record)** | $278{,}129{,}550{,}930$ ($12$ digits) | $2 \cdot 3 \cdot 5 \cdot 7 \cdot 11^2 \cdot 29 \cdot 37 \cdot 101^2$ | $576$ | $10$ | $4{,}376$ | $(5555, 6699, 7474)$ & $(5858, 6105, 7777)$ | $128{,}799{,}341$ ($9$ digits) | $+22{,}220$ ($+0.017\%$) |
| **$N_4^{\mathrm{rec}} = 6521 N_3$ ($k=4$, record)** | $1{,}813{,}682{,}801{,}614{,}530$ ($16$ digits) | $6521 \cdot N_3$ | $1{,}152$ | $11$ | $68{,}779$ | $(5555, 6521, 6699, 7474)$ & $(5858, 6105, 6521, 7777)$ | $1{,}118{,}030{,}053{,}591$ ($13$ digits) | $+144{,}896{,}620$ ($+0.013\%$) |

Additional verified geometric invariants:
- $n_0^{1/3} \approx 6{,}026{,}523.26$ (so $p_0 = 6{,}026{,}543 = \lfloor n_0^{1/3}\rfloor + 20$); aspect ratios $a_{\max}/a_{\min} = 1.4700$, $b_{\max}/b_{\min} = 1.5106$; $S_3 / (3 n_0^{2/3}) = 1.014471$.
- $N_3^{1/3} \approx 6{,}527.53$ (so $p = 6521 = \lfloor N_3^{1/3}\rfloor - 6$); aspect ratios $1.3455$, $1.3276$; $\mathrm{HS}_3 / (3 N_3^{2/3}) = 1.007614$.
- All base and lifted boxes ($B_1, B_2, C_1(t), C_2(t), R_1, R_2, R_1^{(4)}, R_2^{(4)}$) are primitive ($\gcd = 1$).

### 6.2 Recommended JNT Manuscript Proof Blueprint
1. **Section 1 (Introduction & Main Results):** State Rotgé & Tenenbaum's problem $(P_{n,k})$, contrast $k = 2$ (unique via middle divisors $\rho_1(n), \rho_2(n)$) with $k \ge 3$, and state Theorems 1–3:
   - *Theorem 1 (All Dimensions $k \ge 3$):* Explicit primitive counterexample $N_k = p_0^{k-3} n_0$ for every $k \ge 3$.
   - *Theorem 2 (Prime-Power Scaling & Infinitude):* General lifting lemma for $k \ge 2, q > \mathrm{HS}(d_1)$, yielding infinitely many counterexample volumes $n = q^k N_k$ (at least $\gg_k X^{1/k}/\log X$ up to $X$) in every dimension $k \ge 3$.
   - *Theorem 3 (Small Explicit Counterexamples in $k = 3, 4$):* Record volumes $N_3 = 278{,}129{,}550{,}930$ and $N_4^{\mathrm{rec}} = 1{,}813{,}682{,}801{,}614{,}530$.
2. **Section 2 (Refinement-Matrix Construction & Base Cases):** Present the $3 \times 3$ matrix method ($M_0$ and $M_{\mathrm{rec}}$), prove the equal-surface identity and near-cubical heuristics, and summarize the finite divisor-enumeration verification of $n_0$ ($2{,}188$ boxes) and $N_3$ ($4{,}376$ boxes), plus the elementary AM-GM proof for $N_4^{\mathrm{rec}}$.
3. **Section 3 (Proof of Theorem 1 — Arbitrary-Dimension Lifting):** Present the $p_0$-adic factorization $D_i = p_0^{e_i} d_i$, the pigeonhole inequality $m_0 \ge 3 + m_2$, and the 4 clean cases (`1a`, `1b`, `2a`, `2b`) using $\Omega(n_0) = 9$, oddness of $n_0$, 3-variable AM-GM, and $\lfloor n_0^{1/4}\rfloor = 121{,}632$. Note strictness in all non-1a cases.
4. **Section 4 (Proof of Theorem 2 — Prime-Power Scaling & Infinitude):** Short, completely self-contained proof (~1 page) of $q \nmid n$ ($k \ge 2$) and the 2-case dichotomy ($e_i \equiv 1$ vs. $\exists e_{i_0} = 0$).
5. **Section 5 (Formal Verification & Open Questions):** Brief summary of standalone Lean 4.36.0 verification (zero Mathlib, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`), followed by open questions: (i) exact minimal volume $n_{\min}(3) \in (10^8, 278{,}129{,}550{,}930]$; (ii) infinitely many *primitive* / non-homothetic (or squarefree) counterexamples for $k \ge 3$; (iii) arbitrary multiplicity $m \ge 3$ of tied minimal-surface $k$-boxes.

---

## 7. Verified Real Literature References (Metadata Confirmed)

All bibliographic entries below were independently verified via web search in this audit (zero unverified titles, DOIs, or page numbers):

1. **J. Rotgé and G. Tenenbaum**, *On integral boxes of minimal surface*, Journal of Number Theory **289** (2026), 85–95. DOI: `10.1016/j.jnt.2026.05.006`. Preprint: `arXiv:2602.02349 [math.NT]`.
2. **G. Tenenbaum**, *Sur deux fonctions de diviseurs*, Journal of the London Mathematical Society (2) **14** (1976), no. 3, 521–526. DOI: `10.1112/jlms/s2-14.3.521`. Corrigendum: *ibid.* (2) **17** (1978), no. 2, 212. DOI: `10.1112/jlms/s2-17.2.212-s`.
3. **C. Hooley**, *On a new technique and its applications to the theory of numbers*, Proceedings of the London Mathematical Society (3) **38** (1979), no. 1, 115–151. DOI: `10.1112/plms/s3-38.1.115`.
4. **P. Erdős and R. R. Hall**, *The propinquity of divisors*, Bulletin of the London Mathematical Society **11** (1979), no. 3, 304–307. DOI: `10.1112/blms/11.3.304`.
5. **P. Erdős and G. Tenenbaum**, *Sur la structure de la suite des diviseurs d'un entier*, Annales de l'Institut Fourier **31** (1981), no. 1, 17–37. DOI: `10.5802/aif.815`.
6. **P. Erdős and G. Tenenbaum**, *Sur les diviseurs consécutifs d'un entier*, Bulletin de la Société Mathématique de France **111** (1983), 125–145. DOI: `10.24033/bsmf.1981`.
7. **G. Tenenbaum**, *Sur la probabilité qu'un entier possède un diviseur dans un intervalle donné*, Compositio Mathematica **51** (1984), no. 2, 243–263. (Numdam: `https://www.numdam.org/item/CM_1984__51_2_243_0/`).
8. **R. R. Hall and G. Tenenbaum**, *Divisors*, Cambridge Tracts in Mathematics, Vol. 90, Cambridge University Press, Cambridge, 1988. ISBN: `978-0-521-34056-4` (paperback `978-0-521-09167-1`). DOI: `10.1017/CBO9780511566004`.
9. **K. Ford**, *The distribution of integers with a divisor in a given interval*, Annals of Mathematics (2) **168** (2008), no. 2, 367–433. DOI: `10.4007/annals.2008.168.367`.
10. **G. Tenenbaum**, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Graduate Studies in Mathematics, Vol. 163, American Mathematical Society, Providence, RI, 2015. ISBN: `978-0-8218-9854-3`.
11. **J.-M. De Koninck and A. A. B. Razafindrasoanaivolala**, *On the middle divisors of an integer*, Annales Universitatis Scientiarum Budapestinensis de Rolando Eötvös Nominatae, Sectio Computatorica **50** (2020). DOI: `10.71352/ac.50.113`.
12. **L. de Moura and S. Ullrich**, *The Lean 4 Theorem Prover and Programming Language*, in Automated Deduction – CADE 28, Lecture Notes in Computer Science, Vol. 12699, Springer, 2021. DOI: `10.1007/978-3-030-79876-5_37`.
