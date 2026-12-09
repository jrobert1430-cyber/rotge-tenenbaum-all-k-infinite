/-
  Standalone Lean 4.36.0 Kernel-Verified Resolution of Rotgé & Tenenbaum (2026)
  (arXiv:2602.02349 / `Arxiv.«2602.02349».minimum_surface_box_unique`):
  Uniqueness of minimum-surface integral boxes FAILS INFINITELY OFTEN in EVERY
  dimension k ≥ 3.

  Main Results (all verified in standalone Init/Std Lean 4.36.0, zero Mathlib,
  zero `sorry`, zero `native_decide`, standard axioms only):
  1. `main_all_dimensions`: For EVERY k ≥ 3, volume N_k = 6026543^(k-3) * n0
     (where n0 = 218877193308559788381) admits two distinct sorted global
     minimum-surface integral k-boxes:
       C1(k-3) = [4776809] ++ replicate (k-3) 6026543 ++ [6525503, 7021803]
       C2(k-3) = [4854711] ++ replicate (k-3) 6026543 ++ [6147961, 7333411]
  2. `counterexample_k4`: Explicit first dimension k = 4 volume
       N4 = 1319072817193347832748996883
     with two distinct minimal 4-boxes of common half-surface 885013227646862101790.
  3. `prime_power_minimizer_lift`: For ANY k ≥ 2, any non-unique minimal-surface volume n,
     and ANY prime q > halfSurface(d₁), volume q^k * n also has non-unique
     minimal-surface k-boxes.
  4. `rotge_tenenbaum_infinitely_many_all_k`: For EVERY k ≥ 3 and EVERY bound M,
     there exists a volume n ≥ M with two distinct sorted global minimum-surface
     integral k-boxes (combining `main_all_dimensions`, `prime_power_minimizer_lift`, and
     Euclid's infinitude of primes).
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace RotgeTenenbaumAllKInfinite

/-! ## Section 1: Core Definitions -/

/-- Exact half-surface area `∑_{i} ∏_{j ≠ i} d_j` without integer division. -/
def halfSurfaceExact : List Nat → Nat
  | [] => 0
  | x :: xs => xs.prod + x * halfSurfaceExact xs

/-- Division form `∑_{x ∈ d} (d.prod / x)`, matching `∑ n / d_i`. -/
def halfSurfaceDiv (d : List Nat) : Nat :=
  (d.map (fun x => d.prod / x)).sum

/-- Admissible sorted k-box of positive integer edges with exact volume `n`. -/
def IsAdmissible (n k : Nat) (d : List Nat) : Prop :=
  d.length = k ∧ (∀ x ∈ d, 0 < x) ∧ d.Pairwise (· ≤ ·) ∧ d.prod = n

/-- Global minimum-surface k-box of volume `n`. -/
def IsMinimizer (n k : Nat) (d : List Nat) : Prop :=
  IsAdmissible n k d ∧
    ∀ e : List Nat, IsAdmissible n k e → halfSurfaceExact d ≤ halfSurfaceExact e

/-- General k-dimensional uniqueness statement for volume `n`. -/
def UniqueMinBoxInDim (k : Nat) : Prop :=
  ∀ n : Nat, 1 ≤ n →
    ∀ d₁ d₂ : List Nat, IsMinimizer n k d₁ → IsMinimizer n k d₂ → d₁ = d₂

theorem list_prod_pos {L : List Nat} (h : ∀ x ∈ L, 0 < x) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons]
    exact Nat.mul_pos (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem dvd_list_prod {L : List Nat} {x : Nat} (hx : x ∈ L) : x ∣ L.prod := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.prod_cons]
    rcases hx with rfl | hmem
    · exact Nat.dvd_mul_right x ys.prod
    · exact Nat.dvd_mul_left_of_dvd (ih hmem) y

theorem sum_map_mul_left (c : Nat) (L : List Nat) :
    (L.map (fun x => c * x)).sum = c * L.sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem halfSurfaceExact_eq_halfSurfaceDiv (d : List Nat) (hpos : ∀ x ∈ d, 0 < x) :
    halfSurfaceExact d = halfSurfaceDiv d := by
  induction d with
  | nil => simp [halfSurfaceExact, halfSurfaceDiv]
  | cons x xs ih =>
    have hx : 0 < x := hpos x (by simp)
    have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hpos y (by simp [hy])
    simp only [halfSurfaceExact, halfSurfaceDiv, List.map_cons, List.sum_cons, List.prod_cons]
    rw [Nat.mul_div_cancel_left xs.prod hx, ih hxs]
    congr 1
    have hmap : xs.map (fun y => (x * xs.prod) / y) = xs.map (fun y => x * (xs.prod / y)) := by
      apply List.map_congr_left
      intro y hy
      exact Nat.mul_div_assoc x (dvd_list_prod hy)
    rw [hmap]
    have hcomp : xs.map (fun y => x * (xs.prod / y)) = (xs.map (fun y => xs.prod / y)).map (fun z => x * z) := by
      rw [List.map_map]; rfl
    rw [hcomp, sum_map_mul_left]
    rfl

theorem prod_map_mul (c : Nat) (d : List Nat) :
    (d.map (fun x => c * x)).prod = c ^ d.length * d.prod := by
  induction d with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, Nat.pow_succ]
    ac_rfl

theorem halfSurfaceExact_map_mul (c : Nat) (d : List Nat) :
    halfSurfaceExact (d.map (fun x => c * x)) = c ^ (d.length - 1) * halfSurfaceExact d := by
  induction d with
  | nil => simp [halfSurfaceExact]
  | cons x xs ih =>
    cases xs with
    | nil => simp [halfSurfaceExact]
    | cons y ys =>
      have hprod : ((y :: ys).map (fun z => c * z)).prod = c ^ (y :: ys).length * (y :: ys).prod :=
        prod_map_mul c (y :: ys)
      rw [List.map_cons, halfSurfaceExact, hprod, ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      have hpow : c * c ^ ys.length = c ^ (ys.length + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have h1 : c * x * (c ^ ys.length * halfSurfaceExact (y :: ys)) =
          c ^ (ys.length + 1) * (x * halfSurfaceExact (y :: ys)) := by
        rw [← hpow]; ac_rfl
      rw [h1, ← Nat.mul_add]
      rfl

theorem halfSurfaceExact_append (a b : List Nat) :
    halfSurfaceExact (a ++ b) = halfSurfaceExact a * b.prod + a.prod * halfSurfaceExact b := by
  induction a with
  | nil => simp [halfSurfaceExact]
  | cons x xs ih =>
    simp only [List.cons_append, halfSurfaceExact, List.prod_append, List.prod_cons, ih]
    rw [Nat.add_mul, Nat.mul_add]
    have h1 : x * (halfSurfaceExact xs * b.prod) = x * halfSurfaceExact xs * b.prod := by ac_rfl
    have h2 : x * (xs.prod * halfSurfaceExact b) = x * xs.prod * halfSurfaceExact b := by ac_rfl
    rw [h1, h2, Nat.add_assoc]

theorem list_prod_replicate (t p : Nat) : (List.replicate t p).prod = p ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [List.replicate_succ, List.prod_cons, ih, Nat.pow_succ, Nat.mul_comm]

theorem halfSurfaceExact_replicate (t p : Nat) :
    halfSurfaceExact (List.replicate t p) = t * p ^ (t - 1) := by
  induction t with
  | zero => simp [halfSurfaceExact]
  | succ t ih =>
    cases t with
    | zero => simp [halfSurfaceExact]
    | succ t' =>
      simp only [List.replicate_succ, halfSurfaceExact, list_prod_replicate,
        Nat.add_sub_cancel] at ih ⊢
      rw [ih]
      have h1 : p * ((t' + 1) * p ^ t') = (t' + 1) * p ^ (t' + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      have h2 : (p :: List.replicate t' p).prod = p ^ (t' + 1) := by
        rw [List.prod_cons, list_prod_replicate, Nat.pow_succ, Nat.mul_comm]
      rw [h1, h2]
      simp only [Nat.add_mul, Nat.one_mul]
      omega

/-! ## Section 2: Elementary Primality, Euclid's Theorem, and p-Valuation -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Fast odd-only trial division primality checker. -/
def noDivOdd (p : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (p % (2 * k + 3) != 0) && noDivOdd p k

def isPrimeOdd (p halfBound : Nat) : Bool :=
  (p ≥ 3) && (p % 2 != 0) &&
  ((2 * halfBound + 1) * (2 * halfBound + 1) ≥ p) &&
  (2 * halfBound + 1 < p) &&
  noDivOdd p halfBound

theorem noDivOdd_sound {p hb k : Nat} (h : noDivOdd p hb = true)
    (hk : k < hb) : p % (2 * k + 3) ≠ 0 := by
  induction hb with
  | zero => omega
  | succ hb ih =>
    simp only [noDivOdd, Bool.and_eq_true, bne_iff_ne] at h
    by_cases heq : k = hb
    · rw [heq]; exact h.1
    · exact ih h.2 (by omega)

theorem prime_of_isPrimeOdd {p hb : Nat} (hp : isPrimeOdd p hb = true) : IsPrime p := by
  simp only [isPrimeOdd, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp
  obtain ⟨⟨⟨⟨hp3, hodd⟩, hsq⟩, hlt⟩, hnd⟩ := hp
  refine ⟨by omega, fun d ⟨q, hq⟩ => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; simp at hq; omega
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases hdp : d = p
  · exact Or.inr hdp
  have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq; omega
  have hq1 : q ≠ 1 := by intro h1; subst h1; simp at hq; exact hdp hq.symm
  have hd_ge2 : 2 ≤ d := by omega
  have hq_ge2 : 2 ≤ q := by omega
  have check_small : ∀ x, 2 ≤ x → x ≤ 2 * hb + 1 → x ∣ p → False := by
    intro x hx2 hxb hx_dvd
    have hx_mod : p % x = 0 := Nat.mod_eq_zero_of_dvd hx_dvd
    by_cases heven : x % 2 = 0
    · have h2dvd : 2 ∣ x := Nat.dvd_of_mod_eq_zero heven
      have h2p : 2 ∣ p := Nat.dvd_trans h2dvd hx_dvd
      exact hodd (Nat.mod_eq_zero_of_dvd h2p)
    · have hx3 : 3 ≤ x := by omega
      let k := (x - 3) / 2
      have hkx : 2 * k + 3 = x := by omega
      have hkhb : k < hb := by omega
      have hne := noDivOdd_sound hnd hkhb
      rw [hkx] at hne
      exact hne hx_mod
  by_cases hdb : d ≤ 2 * hb + 1
  · exact False.elim (check_small d hd_ge2 hdb ⟨q, hq⟩)
  · have hqb : q ≤ 2 * hb + 1 := Nat.le_of_not_lt fun hgt => by
      have h1 : 2 * hb + 2 ≤ d := by omega
      have h2 : 2 * hb + 2 ≤ q := by omega
      have hmul : (2 * hb + 2) * (2 * hb + 2) ≤ d * q := Nat.mul_le_mul h1 h2
      have hgt_sq : (2 * hb + 1) * (2 * hb + 1) < (2 * hb + 2) * (2 * hb + 2) :=
        Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
      omega
    exact False.elim (check_small q hq_ge2 hqb ⟨d, by rw [Nat.mul_comm]; exact hq⟩)

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg := hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a)
  rcases hg with h1 | h2
  · right
    have hcop : Nat.Coprime p a := h1
    exact hcop.dvd_of_dvd_mul_left h
  · left
    rw [← h2]
    exact Nat.gcd_dvd_right p a

theorem prime_dvd_list_prod {p : Nat} (hp : IsPrime p) {L : List Nat}
    (h : p ∣ L.prod) : ∃ x ∈ L, p ∣ x := by
  induction L with
  | nil =>
    simp only [List.prod_nil] at h
    have := Nat.dvd_one.mp h
    have := hp.1
    omega
  | cons x xs ih =>
    simp only [List.prod_cons] at h
    rcases prime_dvd_mul hp h with hx | hxs
    · exact ⟨x, by simp, hx⟩
    · obtain ⟨y, hy, hpy⟩ := ih hxs
      exact ⟨y, by simp [hy], hpy⟩

theorem prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with hk | ha
    · exact ih hk
    · exact ha

theorem dvd_prime_mul {p m d : Nat} (hp : IsPrime p)
    (h : d ∣ p * m) : d ∣ m ∨ ∃ d', d = p * d' ∧ d' ∣ m := by
  obtain ⟨k, hk⟩ := h
  have hpk : p ∣ d * k := ⟨m, hk.symm⟩
  rcases prime_dvd_mul hp hpk with ⟨d', hd'⟩ | ⟨k', hk'⟩
  · right
    refine ⟨d', hd', ⟨k, ?_⟩⟩
    have hp0 : 0 < p := by have := hp.1; omega
    have : p * m = p * (d' * k) := by rw [hk, hd', Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hp0 this
  · left
    refine ⟨k', ?_⟩
    have hp0 : 0 < p := by have := hp.1; omega
    have : p * m = p * (d * k') := by rw [hk, hk', Nat.mul_left_comm]
    exact Nat.eq_of_mul_eq_mul_left hp0 this

theorem nat_strong_ind {P : Nat → Prop} (step : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  have aux : ∀ bound n, n ≤ bound → P n := by
    intro bound
    induction bound with
    | zero =>
      intro n hn
      apply step n
      intro m hm; omega
    | succ b ih =>
      intro n hn
      apply step n
      intro m hm
      exact ih m (by omega)
  intro n
  exact aux n n (Nat.le_refl n)

/-- Factor out the exact power of a prime `p` from any positive `x`. -/
theorem factor_prime_val (p : Nat) (hp : IsPrime p) :
    ∀ x : Nat, 0 < x → ∃ e d : Nat, x = p ^ e * d ∧ ¬ (p ∣ d) ∧ 0 < d := by
  apply nat_strong_ind
  intro x ih hx
  by_cases hpd : p ∣ x
  · obtain ⟨y, rfl⟩ := hpd
    have hy_pos : 0 < y := by
      rcases Nat.eq_zero_or_pos y with rfl | hpos
      · simp at hx
      · exact hpos
    have hy_lt : y < p * y := by
      have hp2 := hp.1
      calc y = 1 * y := (Nat.one_mul y).symm
        _ < p * y := Nat.mul_lt_mul_of_pos_right (by omega) hy_pos
    obtain ⟨e, d, hy_eq, hnd, hd_pos⟩ := ih y hy_lt hy_pos
    refine ⟨e + 1, d, ?_, hnd, hd_pos⟩
    rw [hy_eq, Nat.pow_succ]; ac_rfl
  · exact ⟨0, x, by simp, hpd, hx⟩

/-- Uniqueness of prime-power factorization `p^e1 * d1 = p^e2 * d2` with `p ∤ d1, p ∤ d2`. -/
theorem prime_pow_mul_inj {p e₁ e₂ d₁ d₂ : Nat} (hp : IsPrime p)
    (hnd₁ : ¬ p ∣ d₁) (hnd₂ : ¬ p ∣ d₂)
    (heq : p ^ e₁ * d₁ = p ^ e₂ * d₂) : e₁ = e₂ ∧ d₁ = d₂ := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hle : ∀ a b u v, ¬ p ∣ u → ¬ p ∣ v → p ^ a * u = p ^ b * v → a ≤ b := by
    intro a b u v _ hnv h
    apply Classical.byContradiction
    intro hgt
    have hab : b < a := Nat.lt_of_not_ge hgt
    obtain ⟨k, hk⟩ : ∃ k, a = b + (k + 1) := ⟨a - b - 1, by omega⟩
    rw [hk, Nat.pow_add, Nat.mul_assoc] at h
    have hpb : 0 < p ^ b := Nat.pow_pos hp0
    have h2 : p ^ (k + 1) * u = v := Nat.eq_of_mul_eq_mul_left hpb h
    have hpv : p ∣ v := by
      rw [← h2, Nat.pow_succ]; exact ⟨p ^ k * u, by ac_rfl⟩
    exact hnv hpv
  have h1 : e₁ ≤ e₂ := hle e₁ e₂ d₁ d₂ hnd₁ hnd₂ heq
  have h2 : e₂ ≤ e₁ := hle e₂ e₁ d₂ d₁ hnd₂ hnd₁ heq.symm
  have he : e₁ = e₂ := Nat.le_antisymm h1 h2
  subst he
  have hpe : 0 < p ^ e₁ := Nat.pow_pos hp0
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hpe heq⟩

/-- Factor every entry of a list `D` into `(e_i, d_i)` with `D_i = p^{e_i} d_i`, `p ∤ d_i`. -/
theorem factor_list_prime (p : Nat) (hp : IsPrime p) (D : List Nat) (hpos : ∀ x ∈ D, 0 < x) :
    ∃ L : List (Nat × Nat),
      D = L.map (fun ed => p ^ ed.1 * ed.2) ∧
      (∀ ed ∈ L, ¬ p ∣ ed.2 ∧ 0 < ed.2) ∧
      D.prod = p ^ (L.map Prod.fst).sum * (L.map Prod.snd).prod := by
  induction D with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨e, d, rfl, hnd, hdpos⟩ := factor_prime_val p hp x (hpos x (by simp))
    obtain ⟨L, hxs_eq, hL_prop, hxs_prod⟩ := ih (fun y hy => hpos y (by simp [hy]))
    refine ⟨(e, d) :: L, ?_, ?_, ?_⟩
    · simp [hxs_eq]
    · intro ed hed
      simp only [List.mem_cons] at hed
      rcases hed with rfl | hmem
      · exact ⟨hnd, hdpos⟩
      · exact hL_prop ed hmem
    · simp only [List.prod_cons, List.map_cons, List.sum_cons, hxs_prod, Nat.pow_add]
      ac_rfl

theorem prime_not_dvd_prod {p : Nat} (hp : IsPrime p) {L : List Nat}
    (h : ∀ x ∈ L, ¬ p ∣ x) : ¬ p ∣ L.prod := by
  intro hdvd
  obtain ⟨x, hx, hpx⟩ := prime_dvd_list_prod hp hdvd
  exact h x hx hpx

/-- Factorial for Euclid's proof of infinitely many primes. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => simp [fact]
  | succ n ih => simp only [fact]; exact Nat.mul_pos (Nat.succ_pos n) ih

theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fact]
    by_cases heq : k = n + 1
    · rw [heq]; exact Nat.dvd_mul_right (n + 1) (fact n)
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) (n + 1)

/-- Find the smallest divisor `≥ 2` of `m` (starting at `d = 2`). -/
theorem exists_prime_dvd : ∀ {m : Nat}, 2 ≤ m → ∃ q, IsPrime q ∧ q ∣ m := by
  intro m
  revert m
  apply nat_strong_ind
  intro m ih hm
  by_cases hprim : ∀ d, d ∣ m → d = 1 ∨ d = m
  · exact ⟨m, ⟨hm, hprim⟩, Nat.dvd_refl m⟩
  · have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
      apply Classical.byContradiction
      intro hnot
      apply hprim
      intro d hd
      apply Classical.byContradiction
      intro hne
      apply hnot
      exact ⟨d, hd, fun h1 => hne (Or.inl h1), fun hm' => hne (Or.inr hm')⟩
    obtain ⟨d, hd, hd1, hdm⟩ := hex
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
    have hd_lt : d < m := by omega
    have hd_ge2 : 2 ≤ d := by omega
    obtain ⟨q, hqp, hqd⟩ := ih d hd_lt hd_ge2
    exact ⟨q, hqp, Nat.dvd_trans hqd hd⟩

/-- Euclid's theorem: for every bound `B`, there exists a prime `q > B`. -/
theorem exists_prime_gt (B : Nat) : ∃ q, IsPrime q ∧ B < q := by
  have hm : 2 ≤ fact B + 1 := by have := fact_pos B; omega
  obtain ⟨q, hqp, hqm⟩ := exists_prime_dvd hm
  refine ⟨q, hqp, ?_⟩
  apply Classical.byContradiction
  intro hle
  have hqB : q ≤ B := Nat.le_of_not_gt hle
  have hq1 : 1 ≤ q := by have := hqp.1; omega
  have hqf : q ∣ fact B := dvd_fact hq1 hqB
  have hq_one : q ∣ 1 := (Nat.dvd_add_right hqf).mp hqm
  have := Nat.dvd_one.mp hq_one
  have := hqp.1
  omega

/-! ## Section 3: Base Case `k = 3` (`n0 = 218877193308559788381`) & Omega-Bound -/

def n0 : Nat := 218877193308559788381
def B1a : Nat := 4776809
def B1b : Nat := 6525503
def B1c : Nat := 7021803
def B2a : Nat := 4854711
def B2b : Nat := 6147961
def B2c : Nat := 7333411
def S3 : Nat := 110533689768463
def p0 : Nat := 6026543

theorem p3_prime : IsPrime 3 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso; obtain ⟨k, hk⟩ := hd; omega
  · exact Or.inr rfl

theorem p19_prime   : IsPrime 19      := prime_of_isPrimeOdd (hb := 2)    (by decide)
theorem p71_prime   : IsPrime 71      := prime_of_isPrimeOdd (hb := 4)    (by decide)
theorem p109_prime  : IsPrime 109     := prime_of_isPrimeOdd (hb := 5)    (by decide)
theorem p131_prime  : IsPrime 131     := prime_of_isPrimeOdd (hb := 6)    (by decide)
theorem p457_prime  : IsPrime 457     := prime_of_isPrimeOdd (hb := 11)   (by decide)
theorem p661_prime  : IsPrime 661     := prime_of_isPrimeOdd (hb := 13)   (by decide)
theorem p3541_prime : IsPrime 3541    := prime_of_isPrimeOdd (hb := 30)   (by decide)
theorem p0_prime    : IsPrime p0      := prime_of_isPrimeOdd (hb := 1227) (by decide)

theorem p0_not_dvd_n0 : ¬ p0 ∣ n0 := by
  intro h
  have hm : n0 % p0 = 0 := Nat.mod_eq_zero_of_dvd h
  have hne : n0 % p0 ≠ 0 := by decide
  exact hne hm

def mulDivs (p : Nat) (ds : List Nat) : List Nat :=
  ds ++ ds.map (p * ·)

theorem mem_mulDivs_of_dvd {p m d : Nat} {ds : List Nat}
    (hp : IsPrime p) (hds : ∀ x, x ∣ m → x ∈ ds) (hd : d ∣ p * m) :
    d ∈ mulDivs p ds := by
  rw [mulDivs, List.mem_append]
  rcases dvd_prime_mul hp hd with hm | ⟨d', rfl, hm⟩
  · exact Or.inl (hds d hm)
  · exact Or.inr (List.mem_map.mpr ⟨d', hds d' hm, rfl⟩)

def base3541Sq : List Nat := [1, 3541, 3541 * 3541]

theorem dvd_3541Sq_mem {d : Nat} (hd : d ∣ 3541 * (3541 * 1)) : d ∈ base3541Sq := by
  rcases dvd_prime_mul p3541_prime hd with h1 | ⟨d', rfl, h1⟩
  · rcases dvd_prime_mul p3541_prime h1 with h2 | ⟨d'', rfl, h2⟩
    · have h := Nat.dvd_one.mp h2; subst h; decide
    · have h := Nat.dvd_one.mp h2; subst h; decide
  · rcases dvd_prime_mul p3541_prime h1 with h2 | ⟨d'', rfl, h2⟩
    · have h := Nat.dvd_one.mp h2; subst h; decide
    · have h := Nat.dvd_one.mp h2; subst h; decide

def allDivsN0 : List Nat :=
  mulDivs 3 (mulDivs 19 (mulDivs 71 (mulDivs 109 (mulDivs 131
    (mulDivs 457 (mulDivs 661 base3541Sq))))))

theorem dvd_n0_mem_allDivsN0 {d : Nat} (hd : d ∣ n0) : d ∈ allDivsN0 := by
  have hN : n0 = 3 * (19 * (71 * (109 * (131 * (457 * (661 * (3541 * (3541 * 1)))))))) := by decide
  rw [hN] at hd
  apply mem_mulDivs_of_dvd p3_prime _ hd
  intro x hx; apply mem_mulDivs_of_dvd p19_prime _ hx
  intro x hx; apply mem_mulDivs_of_dvd p71_prime _ hx
  intro x hx; apply mem_mulDivs_of_dvd p109_prime _ hx
  intro x hx; apply mem_mulDivs_of_dvd p131_prime _ hx
  intro x hx; apply mem_mulDivs_of_dvd p457_prime _ hx
  intro x hx; apply mem_mulDivs_of_dvd p661_prime _ hx
  intro x hx; exact dvd_3541Sq_mem hx

def smallDivsX : List Nat := allDivsN0.filter (fun x => x * x * x ≤ n0)
def smallDivsY : List Nat := allDivsN0.filter (fun y => y * y ≤ n0)

def checkAllBoxes3 : Bool :=
  smallDivsX.all fun x =>
    smallDivsY.all fun y =>
      if x ≤ y && n0 % (x * y) == 0 then
        let z := n0 / (x * y)
        if y ≤ z then S3 ≤ x * y + y * z + z * x else true
      else true

theorem checkAllBoxes3_true : checkAllBoxes3 = true := by decide

theorem lower_bound_boxes3_sorted {x y z : Nat}
    (hx0 : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hprod : x * y * z = n0) :
    S3 ≤ x * y + y * z + z * x := by
  have hx_dvd : x ∣ n0 := ⟨y * z, by rw [← hprod, Nat.mul_assoc]⟩
  have hy_dvd : y ∣ n0 := ⟨x * z, by rw [← hprod, Nat.mul_comm x y, Nat.mul_assoc]⟩
  have hx3 : x * x * x ≤ n0 := by
    have h1 : x * x ≤ x * y := Nat.mul_le_mul_left x hxy
    have h2 : x * x * x ≤ x * y * z := Nat.mul_le_mul h1 (Nat.le_trans hxy hyz)
    omega
  have hy2 : y * y ≤ n0 := by
    have h1 : 1 * (y * y) ≤ x * (y * z) := Nat.mul_le_mul hx0 (Nat.mul_le_mul_left y hyz)
    rw [Nat.one_mul, ← Nat.mul_assoc, hprod] at h1
    exact h1
  have hx_mem : x ∈ smallDivsX := by
    simp only [smallDivsX, List.mem_filter, decide_eq_true_eq]
    exact ⟨dvd_n0_mem_allDivsN0 hx_dvd, hx3⟩
  have hy_mem : y ∈ smallDivsY := by
    simp only [smallDivsY, List.mem_filter, decide_eq_true_eq]
    exact ⟨dvd_n0_mem_allDivsN0 hy_dvd, hy2⟩
  have hall := List.all_eq_true.mp checkAllBoxes3_true x hx_mem
  have hall2 := List.all_eq_true.mp hall y hy_mem
  have hxy_pos : 0 < x * y := Nat.mul_pos hx0 (Nat.lt_of_lt_of_le hx0 hxy)
  have hmod : n0 % (x * y) = 0 := by rw [← hprod]; exact Nat.mul_mod_right (x * y) z
  have hdiv : n0 / (x * y) = z := by rw [← hprod]; exact Nat.mul_div_cancel_left z hxy_pos
  simp only [hxy, hmod, hdiv, hyz, decide_true, Bool.and_self, ite_true, beq_self_eq_true] at hall2
  exact of_decide_eq_true hall2

theorem lower_bound_boxes3_any {x y z : Nat}
    (hx0 : 0 < x) (hy0 : 0 < y) (hz0 : 0 < z) (hprod : x * y * z = n0) :
    S3 ≤ x * y + y * z + z * x := by
  have sym : ∀ a b c, 0 < a → 0 < b → 0 < c → a ≤ b → b ≤ c → a * b * c = n0 →
      S3 ≤ a * b + b * c + c * a :=
    fun a b c ha _ _ hab hbc hp => lower_bound_boxes3_sorted ha hab hbc hp
  by_cases hxy : x ≤ y
  · by_cases hyz : y ≤ z
    · exact sym x y z hx0 hy0 hz0 hxy hyz hprod
    · by_cases hxz : x ≤ z
      · have := sym x z y hx0 hz0 hy0 hxz (by omega) (by rw [← hprod]; ac_rfl)
        have heq : x * z + z * y + y * x = x * y + y * z + z * x := by ac_rfl
        omega
      · have := sym z x y hz0 hx0 hy0 (by omega) hxy (by rw [← hprod]; ac_rfl)
        have heq : z * x + x * y + y * z = x * y + y * z + z * x := by ac_rfl
        omega
  · by_cases hxz : x ≤ z
    · have := sym y x z hy0 hx0 hz0 (by omega) hxz (by rw [← hprod]; ac_rfl)
      have heq : y * x + x * z + z * y = x * y + y * z + z * x := by ac_rfl
      omega
    · by_cases hyz : y ≤ z
      · have := sym y z x hy0 hz0 hx0 hyz (by omega) (by rw [← hprod]; ac_rfl)
        have heq : y * z + z * x + x * y = x * y + y * z + z * x := by ac_rfl
        omega
      · have := sym z y x hz0 hy0 hx0 (by omega) (by omega) (by rw [← hprod]; ac_rfl)
        have heq : z * y + y * x + x * z = x * y + y * z + z * x := by ac_rfl
        omega

/-! ### Omega(n0) = 9 Bound: At Most 9 Factors `> 1` Can Divide `n0` -/

theorem split_mem_list {L : List Nat} {x : Nat} (hx : x ∈ L) :
    ∃ L₁ L₂, L = L₁ ++ x :: L₂ := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨[], ys, rfl⟩
    · obtain ⟨L₁, L₂, rfl⟩ := ih hmem
      exact ⟨y :: L₁, L₂, rfl⟩

theorem length_le_of_prod_dvd_prime_list :
    ∀ (P L : List Nat), (∀ p ∈ P, IsPrime p) → (∀ x ∈ L, 1 < x) →
      L.prod ∣ P.prod → L.length ≤ P.length := by
  intro P
  induction P with
  | nil =>
    intro L _ hgt hdvd
    cases L with
    | nil => simp
    | cons x xs =>
      simp only [List.prod_nil, List.prod_cons] at hdvd
      have h1 : x * xs.prod = 1 := Nat.dvd_one.mp hdvd
      have hx_le : x ≤ 1 := Nat.le_of_dvd (by omega) ⟨xs.prod, h1.symm⟩
      have := hgt x (by simp)
      omega
  | cons p ps ih =>
    intro L hP hgt hdvd
    have hp : IsPrime p := hP p (by simp)
    have hps : ∀ q ∈ ps, IsPrime q := fun q hq => hP q (by simp [hq])
    simp only [List.prod_cons] at hdvd
    rcases dvd_prime_mul hp hdvd with hdiv_ps | ⟨q, hLq, hq_ps⟩
    · have := ih L hps hgt hdiv_ps
      simp only [List.length_cons]; omega
    · have hpL : p ∣ L.prod := ⟨q, hLq⟩
      obtain ⟨x, hx_mem, hpx⟩ := prime_dvd_list_prod hp hpL
      obtain ⟨L₁, L₂, rfl⟩ := split_mem_list hx_mem
      obtain ⟨y, rfl⟩ := hpx
      have hprod_eq : (L₁ ++ (p * y) :: L₂).prod = p * (y * (L₁ ++ L₂).prod) := by
        simp only [List.prod_append, List.prod_cons]; ac_rfl
      have hp0 : 0 < p := by have := hp.1; omega
      have hq_eq : q = y * (L₁ ++ L₂).prod := by
        have : p * q = p * (y * (L₁ ++ L₂).prod) := by rw [← hLq, hprod_eq]
        exact Nat.eq_of_mul_eq_mul_left hp0 this
      rw [hq_eq] at hq_ps
      by_cases hy1 : y ≤ 1
      · have hy_pos : 0 < y := by
          have := hgt (p * y) (by simp)
          rcases Nat.eq_zero_or_pos y with rfl | hpos
          · simp at this
          · exact hpos
        have hy_eq1 : y = 1 := by omega
        subst hy_eq1
        simp only [Nat.one_mul] at hq_ps
        have hgt' : ∀ z ∈ L₁ ++ L₂, 1 < z := fun z hz => by
          apply hgt z
          simp only [List.mem_append, List.mem_cons] at hz ⊢
          rcases hz with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        have hlen := ih (L₁ ++ L₂) hps hgt' hq_ps
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      · have hgt' : ∀ z ∈ y :: (L₁ ++ L₂), 1 < z := fun z hz => by
          simp only [List.mem_cons, List.mem_append] at hz
          rcases hz with rfl | h1 | h2
          · omega
          · exact hgt z (by simp [h1])
          · exact hgt z (by simp [h2])
        have hdvd' : (y :: (L₁ ++ L₂)).prod ∣ ps.prod := by
          simp only [List.prod_cons]; exact hq_ps
        have hlen := ih (y :: (L₁ ++ L₂)) hps hgt' hdvd'
        simp only [List.length_cons, List.length_append] at hlen ⊢
        omega

def primesN0 : List Nat := [3, 19, 71, 109, 131, 457, 661, 3541, 3541]

theorem primesN0_all_prime : ∀ p ∈ primesN0, IsPrime p := by
  intro p hp
  simp only [primesN0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p3_prime
  · exact p19_prime
  · exact p71_prime
  · exact p109_prime
  · exact p131_prime
  · exact p457_prime
  · exact p661_prime
  · exact p3541_prime
  · exact p3541_prime

theorem primesN0_prod : primesN0.prod = n0 := by decide

theorem count_gt_one_le_9 {L : List Nat} (hgt : ∀ x ∈ L, 1 < x) (hdvd : L.prod ∣ n0) :
    L.length ≤ 9 := by
  rw [← primesN0_prod] at hdvd
  have h := length_le_of_prod_dvd_prime_list primesN0 L primesN0_all_prime hgt hdvd
  simpa [primesN0] using h

theorem odd_dvd_n0_ge_3 {d : Nat} (hd1 : 1 < d) (hdvd : d ∣ n0) : 3 ≤ d := by
  apply Classical.byContradiction
  intro hlt
  have hd2 : d = 2 := by omega
  subst hd2
  have hm : n0 % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hne : n0 % 2 ≠ 0 := by decide
  exact hne hm

/-! ### 3-Variable AM-GM in Pure `Nat` via Exact Difference-Parametrization -/

theorem am_gm_3_sorted {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    27 * a * b * c ≤ (a + b + c) ^ 3 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = a + u := ⟨b - a, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, c = a + u + v := ⟨c - (a + u), by omega⟩
  have hsum : a + (a + u) + (a + u + v) = 3 * a + (2 * u + v) := by omega
  rw [hsum]
  let s := 2 * u + v
  change 27 * a * (a + u) * (a + u + v) ≤ (3 * a + s) ^ 3
  have hpow3 : (3 * a + s) ^ 3 =
      27 * (a * a * a) + 27 * (a * a * s) + 9 * (a * (s * s)) + s * (s * s) := by
    have h1 : (3 * a + s) ^ 3 = (3 * a + s) * ((3 * a + s) * (3 * a + s)) := by
      simp [Nat.pow_succ, Nat.mul_assoc]
    rw [h1]
    simp only [Nat.add_mul, Nat.mul_add]
    have t1 : 3 * a * (3 * a * (3 * a)) = 27 * (a * a * a) := by ac_rfl
    have t2 : 3 * a * (3 * a * s) = 9 * (a * a * s) := by ac_rfl
    have t3 : 3 * a * (s * (3 * a)) = 9 * (a * a * s) := by ac_rfl
    have t4 : s * (3 * a * (3 * a)) = 9 * (a * a * s) := by ac_rfl
    have t5 : 3 * a * (s * s) = 3 * (a * (s * s)) := by ac_rfl
    have t6 : s * (3 * a * s) = 3 * (a * (s * s)) := by ac_rfl
    have t7 : s * (s * (3 * a)) = 3 * (a * (s * s)) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6, t7]
    omega
  have hlhs : 27 * a * (a + u) * (a + u + v) =
      27 * (a * a * a) + 27 * (a * a * s) + 27 * (a * (u * u + u * v)) := by
    have hs : s = 2 * u + v := rfl
    simp only [Nat.add_mul, Nat.mul_add, hs]
    have e1 : 27 * a * a * a = 27 * (a * a * a) := by ac_rfl
    have e2 : 27 * a * a * u = 27 * (a * a * u) := by ac_rfl
    have e3 : 27 * a * u * a = 27 * (a * a * u) := by ac_rfl
    have e4 : 27 * a * a * v = 27 * (a * a * v) := by ac_rfl
    have e5 : 27 * a * u * u = 27 * (a * (u * u)) := by ac_rfl
    have e6 : 27 * a * u * v = 27 * (a * (u * v)) := by ac_rfl
    have e7 : a * a * (2 * u) = 2 * (a * a * u) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6, e7]
    omega
  have hsq : 3 * (u * u + u * v) ≤ s * s := by
    have hs : s = 2 * u + v := rfl
    rw [hs]
    simp only [Nat.add_mul, Nat.mul_add]
    have e1 : 2 * u * (2 * u) = 4 * (u * u) := by ac_rfl
    have e2 : 2 * u * v = 2 * (u * v) := by ac_rfl
    have e3 : v * (2 * u) = 2 * (u * v) := by ac_rfl
    rw [e1, e2, e3]
    omega
  have hquad : 27 * (a * (u * u + u * v)) ≤ 9 * (a * (s * s)) := by
    have h1 : 9 * (a * (3 * (u * u + u * v))) ≤ 9 * (a * (s * s)) :=
      Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left a hsq)
    have h2 : 9 * (a * (3 * (u * u + u * v))) = 27 * (a * (u * u + u * v)) := by
      have : 9 * (a * (3 * (u * u + u * v))) = (9 * 3) * (a * (u * u + u * v)) := by ac_rfl
      exact this
    rw [h2] at h1
    exact h1
  rw [hpow3, hlhs]
  omega

theorem am_gm_3 (a b c : Nat) : 27 * a * b * c ≤ (a + b + c) ^ 3 := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact am_gm_3_sorted hab hbc
    · by_cases hac : a ≤ c
      · have h := am_gm_3_sorted hac (by omega : c ≤ b)
        have h1 : 27 * a * c * b = 27 * a * b * c := by ac_rfl
        have h2 : a + c + b = a + b + c := by omega
        rw [h1, h2] at h; exact h
      · have h := am_gm_3_sorted (by omega : c ≤ a) hab
        have h1 : 27 * c * a * b = 27 * a * b * c := by ac_rfl
        have h2 : c + a + b = a + b + c := by omega
        rw [h1, h2] at h; exact h
  · by_cases hac : a ≤ c
    · have h := am_gm_3_sorted (by omega : b ≤ a) hac
      have h1 : 27 * b * a * c = 27 * a * b * c := by ac_rfl
      have h2 : b + a + c = a + b + c := by omega
      rw [h1, h2] at h; exact h
    · by_cases hbc : b ≤ c
      · have h := am_gm_3_sorted hbc (by omega : c ≤ a)
        have h1 : 27 * b * c * a = 27 * a * b * c := by ac_rfl
        have h2 : b + c + a = a + b + c := by omega
        rw [h1, h2] at h; exact h
      · have h := am_gm_3_sorted (by omega : c ≤ b) (by omega : b ≤ a)
        have h1 : 27 * c * b * a = 27 * a * b * c := by ac_rfl
        have h2 : c + b + a = a + b + c := by omega
        rw [h1, h2] at h; exact h

/-! ## Section 4: Main Theorem 1 — All Dimensions `k ≥ 3` (`N_k = p0^(k-3) * n0`) -/

def C1 (t : Nat) : List Nat := [B1a] ++ List.replicate t p0 ++ [B1b, B1c]
def C2 (t : Nat) : List Nat := [B2a] ++ List.replicate t p0 ++ [B2b, B2c]

def Nk (t : Nat) : Nat := p0 ^ t * n0

/-- List helpers for Case 1b and Case 2. -/
theorem filter_length_add_not (p : α → Bool) (L : List α) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hpx : p x <;> simp <;> omega

theorem prod_filter_mul_not (p : Nat → Bool) (L : List Nat) :
    (L.filter p).prod * (L.filter (fun x => !p x)).prod = L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.prod_cons]
    cases hpx : p x
    · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, List.prod_cons]
      rw [← ih]; ac_rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, List.prod_cons]
      rw [← ih]; ac_rfl

theorem prod_filter_gt1_eq (L : List Nat) (hpos : ∀ x ∈ L, 0 < x) :
    (L.filter (fun x => decide (1 < x))).prod = L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 < x := hpos x (by simp)
    have hxs := ih (fun y hy => hpos y (by simp [hy]))
    simp only [List.filter_cons, List.prod_cons]
    by_cases h1 : 1 < x
    · simp [h1, hxs]
    · have hx1 : x = 1 := by omega
      subst hx1; simp [hxs]

theorem pow_le_prod_of_ge {L : List Nat} {c : Nat} (hc : ∀ x ∈ L, c ≤ x) :
    c ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.prod_cons, Nat.pow_succ]
    rw [Nat.mul_comm (c ^ xs.length) c]
    exact Nat.mul_le_mul (hc x (by simp)) (ih (fun y hy => hc y (by simp [hy])))

theorem sum_div_ge_count_eq_one (L : List Nat) :
    (L.filter (fun x => decide (x = 1))).length * n0 ≤ (L.map (fun d => n0 / d)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hx1 : x = 1
    · subst hx1
      simp only [decide_true, ite_true, List.length_cons, Nat.div_one, Nat.add_mul, Nat.one_mul]
      rw [Nat.add_comm n0]
      exact Nat.add_le_add_right ih n0
    · simp only [hx1, decide_false, Bool.false_eq_true, ite_false]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem exists_min_le_pow {L : List Nat} (hne : L ≠ []) :
    ∃ m ∈ L, m ^ L.length ≤ L.prod := by
  induction L with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, by simp, by simp⟩
    | cons y ys =>
      obtain ⟨m, hm_mem, hm_le⟩ := ih (by simp)
      by_cases hxm : x ≤ m
      · refine ⟨x, by simp, ?_⟩
        rw [List.length_cons, List.prod_cons, Nat.pow_succ, Nat.mul_comm (x ^ _) x]
        have hpow : x ^ (y :: ys).length ≤ m ^ (y :: ys).length := Nat.pow_le_pow_left hxm _
        exact Nat.mul_le_mul (Nat.le_refl x) (Nat.le_trans hpow hm_le)
      · refine ⟨m, by simp [hm_mem], ?_⟩
        rw [List.length_cons, List.prod_cons, Nat.pow_succ, Nat.mul_comm (m ^ _) m]
        exact Nat.mul_le_mul (by omega) hm_le

theorem sum_ge_mem {L : List Nat} {a : Nat} (ha : a ∈ L) : a ≤ L.sum := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    simp only [List.sum_cons]
    rcases ha with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Arithmetic check for Case 1b (`r1 ∈ {1..9}`): `27 * p0^3 * 3^r * n0^2 ≥ (p0 * S3 + r * n0)^3`. -/
theorem case1b_arith (r : Nat) (hr1 : 1 ≤ r) (hr9 : r ≤ 9) :
    (p0 * S3 + r * n0) ^ 3 ≤ 27 * p0 ^ 3 * 3 ^ r * n0 ^ 2 := by
  have hall : ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat).all
      (fun k => decide ((p0 * S3 + k * n0) ^ 3 ≤ 27 * p0 ^ 3 * 3 ^ k * n0 ^ 2)) = true := by
    decide
  have hmem : r ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  exact of_decide_eq_true (List.all_eq_true.mp hall r hmem)

theorem case2a_arith : 121632 * (p0 * S3 + 21 * n0) ≤ p0 * n0 := by decide
theorem dmin_pow4_bound : n0 < 121633 ^ 4 := by decide
theorem p0_S3_lt_4n0 : p0 * S3 ≤ 4 * n0 := by decide

theorem le_of_pow_three_le {a b : Nat} (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  apply Classical.byContradiction
  intro hgt
  have hba : b < a := Nat.lt_of_not_ge hgt
  have h1 : b * b < a * a := Nat.mul_lt_mul_of_lt_of_le hba (by omega) (by omega)
  have h2 : b * b * b < a * a * a :=
    Nat.mul_lt_mul_of_lt_of_le h1 (by omega) (by omega)
  have hb3 : b ^ 3 = b * b * b := by simp [Nat.pow_succ]
  have ha3 : a ^ 3 = a * a * a := by simp [Nat.pow_succ]
  omega

/-- Partition count & sum invariants for `L : List (Nat × Nat)`. -/
theorem partition_counts (L : List (Nat × Nat)) :
    let L0 := L.filter (fun ed => ed.1 == 0)
    let L1 := L.filter (fun ed => ed.1 == 1)
    let L2 := L.filter (fun ed => decide (2 ≤ ed.1))
    L0.length + L1.length + L2.length = L.length ∧
    L1.length + 2 * L2.length ≤ (L.map Prod.fst).sum := by
  induction L with
  | nil => simp
  | cons ed rest ih =>
    obtain ⟨e, d⟩ := ed
    obtain ⟨ihlen, ihsum⟩ := ih
    simp only [List.filter_cons, List.length_cons, List.map_cons, List.sum_cons]
    rcases e with _ | e1
    · simp only [beq_self_eq_true, (by decide : (0 == 1) = false),
        (by decide : decide (2 ≤ 0) = false), Bool.false_eq_true, ite_true, ite_false, List.length_cons]
      omega
    · rcases e1 with _ | e2
      · simp only [(by decide : (1 == 0) = false), beq_self_eq_true,
          (by decide : decide (2 ≤ 1) = false), Bool.false_eq_true, ite_true, ite_false, List.length_cons]
        omega
      · have h0 : (e2 + 2 == 0) = false := beq_false_of_ne (by omega)
        have h1 : (e2 + 2 == 1) = false := beq_false_of_ne (by omega)
        have h2 : decide (2 ≤ e2 + 2) = true := decide_eq_true (by omega)
        simp only [h0, h1, h2, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
        omega

/-- Product of `snd` over disjoint `e = 0` and `e = 1` sublists divides `(L.map snd).prod`. -/
theorem prod_L0_L1_dvd (L : List (Nat × Nat)) :
    ((L.filter (fun ed => ed.1 == 0)).map Prod.snd).prod *
    ((L.filter (fun ed => ed.1 == 1)).map Prod.snd).prod ∣ (L.map Prod.snd).prod := by
  induction L with
  | nil => simp
  | cons ed rest ih =>
    obtain ⟨e, d⟩ := ed
    simp only [List.filter_cons, List.map_cons, List.prod_cons]
    rcases e with _ | e1
    · simp only [beq_self_eq_true, (by decide : (0 == 1) = false), Bool.false_eq_true, ite_true, ite_false,
        List.map_cons, List.prod_cons]
      rw [Nat.mul_assoc]
      exact Nat.mul_dvd_mul_left d ih
    · rcases e1 with _ | e2
      · simp only [(by decide : (1 == 0) = false), beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false,
          List.map_cons, List.prod_cons]
        rw [Nat.mul_left_comm]
        exact Nat.mul_dvd_mul_left d ih
      · have h0 : (e2 + 2 == 0) = false := beq_false_of_ne (by omega)
        have h1 : (e2 + 2 == 1) = false := beq_false_of_ne (by omega)
        simp only [h0, h1, Bool.false_eq_true, ite_false]
        exact Nat.dvd_mul_left_of_dvd ih d

/-- When `e ≥ 2` list is empty, `prod(L0) * prod(L1) = prod(L)`. -/
theorem prod_L0_L1_eq_of_L2_nil (L : List (Nat × Nat))
    (hL2 : (L.filter (fun ed => decide (2 ≤ ed.1))).length = 0) :
    ((L.filter (fun ed => ed.1 == 0)).map Prod.snd).prod *
    ((L.filter (fun ed => ed.1 == 1)).map Prod.snd).prod = (L.map Prod.snd).prod := by
  induction L with
  | nil => simp
  | cons ed rest ih =>
    obtain ⟨e, d⟩ := ed
    simp only [List.filter_cons, List.map_cons, List.prod_cons] at hL2 ⊢
    rcases e with _ | e1
    · simp only [(by decide : decide (2 ≤ 0) = false), Bool.false_eq_true, ite_false] at hL2
      simp only [beq_self_eq_true, (by decide : (0 == 1) = false), Bool.false_eq_true, ite_true, ite_false,
        List.map_cons, List.prod_cons]
      rw [Nat.mul_assoc, ih hL2]
    · rcases e1 with _ | e2
      · simp only [(by decide : decide (2 ≤ 1) = false), Bool.false_eq_true, ite_false] at hL2
        simp only [(by decide : (1 == 0) = false), beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false,
          List.map_cons, List.prod_cons]
        rw [Nat.mul_left_comm, ih hL2]
      · have h2 : decide (2 ≤ e2 + 2) = true := decide_eq_true (by omega)
        simp only [h2, ite_true, List.length_cons] at hL2
        omega

/-- Lower bound on `halfSurfaceDiv` from `e = 0` and `e = 1` terms when `t ≥ 1`. -/
theorem halfSurface_lower_from_L0_L1 (t : Nat) (ht : 1 ≤ t) (L : List (Nat × Nat))
    (hprod : (L.map Prod.snd).prod = n0) :
    p0 ^ (t - 1) * (p0 * (((L.filter (fun ed => ed.1 == 0)).map Prod.snd).map (fun d => n0 / d)).sum +
                    (((L.filter (fun ed => ed.1 == 1)).map Prod.snd).map (fun d => n0 / d)).sum) ≤
    (L.map (fun ed => (p0 ^ t * n0) / (p0 ^ ed.1 * ed.2))).sum := by
  have hp0_pow : p0 ^ t = p0 ^ (t - 1) * p0 := by
    cases t with
    | zero => omega
    | succ t' => simp [Nat.pow_succ]
  have hp0_pos : 0 < p0 := by decide
  have hrec : ∀ M : List (Nat × Nat), (∀ ed ∈ M, ed.2 ∣ n0) →
      p0 ^ (t - 1) * (p0 * (((M.filter (fun ed => ed.1 == 0)).map Prod.snd).map (fun d => n0 / d)).sum +
                      (((M.filter (fun ed => ed.1 == 1)).map Prod.snd).map (fun d => n0 / d)).sum) ≤
      (M.map (fun ed => (p0 ^ t * n0) / (p0 ^ ed.1 * ed.2))).sum := by
    intro M
    induction M with
    | nil => intro _; simp
    | cons ed rest ih =>
      intro hdvd
      have hd_dvd : ed.2 ∣ n0 := hdvd ed (by simp)
      have hrest := ih (fun x hx => hdvd x (by simp [hx]))
      obtain ⟨e, d⟩ := ed
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      rcases e with _ | e1
      · simp only [beq_self_eq_true, (by decide : (0 == 1) = false), Bool.false_eq_true, ite_true, ite_false,
          List.map_cons, List.sum_cons, Nat.pow_zero, Nat.one_mul]
        have hterm : (p0 ^ t * n0) / d = p0 ^ (t - 1) * (p0 * (n0 / d)) := by
          rw [Nat.mul_div_assoc _ hd_dvd, hp0_pow, Nat.mul_assoc]
        rw [hterm]
        have hlhs : p0 ^ (t - 1) * (p0 * (n0 / d + (((rest.filter (fun ed => ed.1 == 0)).map Prod.snd).map (fun d => n0 / d)).sum) +
            (((rest.filter (fun ed => ed.1 == 1)).map Prod.snd).map (fun d => n0 / d)).sum) =
            p0 ^ (t - 1) * (p0 * (n0 / d)) +
            p0 ^ (t - 1) * (p0 * (((rest.filter (fun ed => ed.1 == 0)).map Prod.snd).map (fun d => n0 / d)).sum +
              (((rest.filter (fun ed => ed.1 == 1)).map Prod.snd).map (fun d => n0 / d)).sum) := by
          rw [Nat.mul_add p0, Nat.add_assoc, Nat.mul_add]
        rw [hlhs]
        exact Nat.add_le_add_left hrest _
      · rcases e1 with _ | e2
        · simp only [(by decide : (1 == 0) = false), beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false,
            List.map_cons, List.sum_cons, Nat.zero_add, Nat.pow_one]
          have hterm : (p0 ^ t * n0) / (p0 * d) = p0 ^ (t - 1) * (n0 / d) := by
            rw [hp0_pow, show p0 ^ (t - 1) * p0 * n0 = p0 * (p0 ^ (t - 1) * n0) by ac_rfl,
                Nat.mul_div_mul_left _ _ hp0_pos, Nat.mul_div_assoc _ hd_dvd]
          rw [hterm]
          have hlhs : p0 ^ (t - 1) * (p0 * (((rest.filter (fun ed => ed.1 == 0)).map Prod.snd).map (fun d => n0 / d)).sum +
              (n0 / d + (((rest.filter (fun ed => ed.1 == 1)).map Prod.snd).map (fun d => n0 / d)).sum)) =
              p0 ^ (t - 1) * (n0 / d) +
              p0 ^ (t - 1) * (p0 * (((rest.filter (fun ed => ed.1 == 0)).map Prod.snd).map (fun d => n0 / d)).sum +
                (((rest.filter (fun ed => ed.1 == 1)).map Prod.snd).map (fun d => n0 / d)).sum) := by
            simp only [Nat.mul_add]; omega
          rw [hlhs]
          exact Nat.add_le_add_left hrest _
        · have h0 : (e2 + 2 == 0) = false := beq_false_of_ne (by omega)
          have h1 : (e2 + 2 == 1) = false := beq_false_of_ne (by omega)
          simp only [h0, h1, Bool.false_eq_true, ite_false]
          exact Nat.le_trans hrest (Nat.le_add_left _ _)
  apply hrec L
  intro ed hed
  rw [← hprod]
  exact dvd_list_prod (List.mem_map.mpr ⟨ed, hed, rfl⟩)

/-- Core lifting lower bound for ALL `t ≥ 1` (`k = t + 3 ≥ 4`). -/
theorem lower_bound_Nk_lift (t : Nat) (ht : 1 ≤ t) (D : List Nat)
    (hlen : D.length = t + 3) (hpos : ∀ x ∈ D, 0 < x) (hvol : D.prod = p0 ^ t * n0) :
    p0 ^ (t - 1) * (p0 * S3 + t * n0) ≤ halfSurfaceExact D := by
  rw [halfSurfaceExact_eq_halfSurfaceDiv D hpos, halfSurfaceDiv, hvol]
  obtain ⟨L, hD_eq, hL_prop, hD_prod⟩ := factor_list_prime p0 p0_prime D hpos
  have hL_len : L.length = t + 3 := by
    have := congrArg List.length hD_eq; simp only [List.length_map] at this; omega
  have hL_nd : ¬ p0 ∣ (L.map Prod.snd).prod := by
    apply prime_not_dvd_prod p0_prime
    intro x hx
    obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hx
    exact (hL_prop ed hed).1
  have hprod_eq : p0 ^ (L.map Prod.fst).sum * (L.map Prod.snd).prod = p0 ^ t * n0 := by
    rw [← hD_prod, hvol]
  obtain ⟨hsum_e, hprod_d⟩ := prime_pow_mul_inj p0_prime hL_nd p0_not_dvd_n0 hprod_eq
  have hmap_sum : (D.map (fun x => (p0 ^ t * n0) / x)).sum =
      (L.map (fun ed => (p0 ^ t * n0) / (p0 ^ ed.1 * ed.2))).sum := by
    rw [hD_eq, List.map_map]; rfl
  rw [hmap_sum]
  refine Nat.le_trans ?_ (halfSurface_lower_from_L0_L1 t ht L hprod_d)
  apply Nat.mul_le_mul_left (p0 ^ (t - 1))
  -- Abbreviate D0 and D1
  let L0 := L.filter (fun ed => ed.1 == 0)
  let L1 := L.filter (fun ed => ed.1 == 1)
  let L2 := L.filter (fun ed => decide (2 ≤ ed.1))
  let D0 := L0.map Prod.snd
  let D1 := L1.map Prod.snd
  obtain ⟨hpart_len, hpart_sum⟩ := partition_counts L
  change L0.length + L1.length + L2.length = L.length at hpart_len
  change L1.length + 2 * L2.length ≤ (L.map Prod.fst).sum at hpart_sum
  have hm_sum : D0.length + D1.length + L2.length = t + 3 := by
    simp only [D0, D1, List.length_map]; omega
  have hm_e : D1.length + 2 * L2.length ≤ t := by
    simp only [D1, List.length_map]; omega
  have hm0_ge3 : 3 ≤ D0.length := by omega
  have ht_le : t ≤ D1.length + 2 * (D0.length - 3) := by omega
  have hD0_pos : ∀ x ∈ D0, 0 < x := by
    intro x hx
    obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hx
    exact (hL_prop ed (List.mem_filter.mp hed).1).2
  have hD1_pos : ∀ x ∈ D1, 0 < x := by
    intro x hx
    obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hx
    exact (hL_prop ed (List.mem_filter.mp hed).1).2
  have hD0D1_dvd : D0.prod * D1.prod ∣ n0 := by
    rw [← hprod_d]; exact prod_L0_L1_dvd L
  have hD0_dvd : D0.prod ∣ n0 := Nat.dvd_trans (Nat.dvd_mul_right D0.prod D1.prod) hD0D1_dvd
  have hD1_dvd : D1.prod ∣ n0 := Nat.dvd_trans (Nat.dvd_mul_left D1.prod D0.prod) hD0D1_dvd
  -- Count elements > 1 in D1
  let D1_gt1 := D1.filter (fun x => decide (1 < x))
  let D1_eq1 := D1.filter (fun x => decide (x = 1))
  have hD1_split : D1_eq1.length + D1_gt1.length = D1.length := by
    have h1 := filter_length_add_not (fun x => decide (x = 1)) D1
    have h2 : D1.filter (fun x => !decide (x = 1)) = D1_gt1 := by
      apply List.filter_congr
      intro x hx
      have hxpos := hD1_pos x hx
      by_cases hx1 : x = 1
      · subst hx1; simp
      · have hgt : 1 < x := by omega
        simp [hx1, hgt]
    rw [← h2]; exact h1
  have hr1_le9 : D1_gt1.length ≤ 9 := by
    apply count_gt_one_le_9
    · intro x hx; exact of_decide_eq_true (List.mem_filter.mp hx).2
    · rw [prod_filter_gt1_eq D1 hD1_pos]; exact hD1_dvd
  have hD1_sum_lb : D1_eq1.length * n0 ≤ (D1.map (fun d => n0 / d)).sum :=
    sum_div_ge_count_eq_one D1
  -- Case split on m0 = D0.length: m0 = 3 vs 4 ≤ m0 ≤ 9 vs m0 ≥ 10
  by_cases hm0_3 : D0.length = 3
  · -- Case 1: m0 = 3 => L2 is empty, D1.length = t, D0.prod * D1.prod = n0
    have hL2_0 : L2.length = 0 := by omega
    have hD1_len : D1.length = t := by omega
    have hD0D1_eq : D0.prod * D1.prod = n0 := by
      rw [← hprod_d]; exact prod_L0_L1_eq_of_L2_nil L hL2_0
    -- Unpack D0 = [d1, d2, d3]
    match hD0_eq : D0 with
    | [d₁, d₂, d₃] =>
      have hd₁_pos : 0 < d₁ := hD0_pos d₁ (by simp)
      have hd₂_pos : 0 < d₂ := hD0_pos d₂ (by simp)
      have hd₃_pos : 0 < d₃ := hD0_pos d₃ (by simp)
      have hD0_prod : d₁ * d₂ * d₃ * D1.prod = n0 := by
        simp only [List.prod_cons, List.prod_nil, Nat.mul_one] at hD0D1_eq
        rw [Nat.mul_assoc d₁ d₂ d₃]; exact hD0D1_eq
      by_cases hr1_0 : D1_gt1.length = 0
      · -- Subcase 1a: r1 = 0 => D1_eq1.length = t, D1.prod = 1, d1 * d2 * d3 = n0
        have hD1_prod1 : D1.prod = 1 := by
          rw [← prod_filter_gt1_eq D1 hD1_pos]
          have hnil : D1_gt1 = [] := List.eq_nil_of_length_eq_zero hr1_0
          change D1_gt1.prod = 1
          rw [hnil]; simp
        rw [hD1_prod1, Nat.mul_one] at hD0_prod
        have hbox3 : S3 ≤ d₁ * d₂ + d₂ * d₃ + d₃ * d₁ :=
          lower_bound_boxes3_any hd₁_pos hd₂_pos hd₃_pos hD0_prod
        have hdiv_eq : (D0.map (fun d => n0 / d)).sum = d₁ * d₂ + d₂ * d₃ + d₃ * d₁ := by
          simp only [hD0_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          have e1 : n0 / d₁ = d₂ * d₃ := by
            rw [← hD0_prod, Nat.mul_assoc]; exact Nat.mul_div_cancel_left (d₂ * d₃) hd₁_pos
          have e2 : n0 / d₂ = d₃ * d₁ := by
            rw [← hD0_prod, show d₁ * d₂ * d₃ = d₂ * (d₃ * d₁) by ac_rfl]
            exact Nat.mul_div_cancel_left (d₃ * d₁) hd₂_pos
          have e3 : n0 / d₃ = d₁ * d₂ := by
            rw [← hD0_prod, Nat.mul_comm (d₁ * d₂) d₃]
            exact Nat.mul_div_cancel_left (d₁ * d₂) hd₃_pos
          rw [e1, e2, e3]; omega
        have heq1_t : D1_eq1.length = t := by omega
        rw [heq1_t] at hD1_sum_lb
        rw [hdiv_eq]
        exact Nat.add_le_add (Nat.mul_le_mul_left p0 hbox3) hD1_sum_lb
      · -- Subcase 1b: 1 ≤ r1 ≤ 9 => 3-variable AM-GM
        have hr1_ge1 : 1 ≤ D1_gt1.length := by omega
        have hu_ge : 3 ^ D1_gt1.length ≤ D1.prod := by
          rw [← prod_filter_gt1_eq D1 hD1_pos]
          apply pow_le_prod_of_ge
          intro x hx
          have hgt1 : 1 < x := of_decide_eq_true (List.mem_filter.mp hx).2
          have hxdvd : x ∣ n0 := Nat.dvd_trans (dvd_list_prod (List.mem_filter.mp hx).1) hD1_dvd
          exact odd_dvd_n0_ge_3 hgt1 hxdvd
        let X := n0 / d₁
        let Y := n0 / d₂
        let Z := n0 / d₃
        have hd₁_dvd : d₁ ∣ n0 := ⟨d₂ * d₃ * D1.prod, by rw [← hD0_prod]; ac_rfl⟩
        have hd₂_dvd : d₂ ∣ n0 := ⟨d₁ * d₃ * D1.prod, by rw [← hD0_prod]; ac_rfl⟩
        have hd₃_dvd : d₃ ∣ n0 := ⟨d₁ * d₂ * D1.prod, by rw [← hD0_prod]; ac_rfl⟩
        have hXYZ : X * Y * Z = D1.prod * n0 ^ 2 := by
          have hd_pos : 0 < d₁ * d₂ * d₃ := Nat.mul_pos (Nat.mul_pos hd₁_pos hd₂_pos) hd₃_pos
          apply Nat.eq_of_mul_eq_mul_left hd_pos
          have h1 : d₁ * d₂ * d₃ * (X * Y * Z) = (d₁ * X) * (d₂ * Y) * (d₃ * Z) := by ac_rfl
          rw [h1, Nat.mul_div_cancel' hd₁_dvd, Nat.mul_div_cancel' hd₂_dvd, Nat.mul_div_cancel' hd₃_dvd]
          have h2 : d₁ * d₂ * d₃ * (D1.prod * n0 ^ 2) = (d₁ * d₂ * d₃ * D1.prod) * n0 ^ 2 := by ac_rfl
          rw [h2, hD0_prod, Nat.pow_succ, Nat.pow_one]; ac_rfl
        have hamgm : 27 * (D1.prod * n0 ^ 2) ≤ (X + Y + Z) ^ 3 := by
          have h := am_gm_3 X Y Z
          rw [show 27 * X * Y * Z = 27 * (X * Y * Z) by ac_rfl, hXYZ] at h
          exact h
        have hpow_lb : (p0 * S3 + D1_gt1.length * n0) ^ 3 ≤ (p0 * (X + Y + Z)) ^ 3 := by
          have ha := case1b_arith D1_gt1.length hr1_ge1 hr1_le9
          have hb : 27 * p0 ^ 3 * 3 ^ D1_gt1.length * n0 ^ 2 ≤ p0 ^ 3 * (27 * (D1.prod * n0 ^ 2)) := by
            have h1 : 27 * p0 ^ 3 * 3 ^ D1_gt1.length * n0 ^ 2 = (27 * p0 ^ 3 * n0 ^ 2) * 3 ^ D1_gt1.length := by ac_rfl
            have h2 : p0 ^ 3 * (27 * (D1.prod * n0 ^ 2)) = (27 * p0 ^ 3 * n0 ^ 2) * D1.prod := by ac_rfl
            rw [h1, h2]
            exact Nat.mul_le_mul_left _ hu_ge
          have hc : p0 ^ 3 * (27 * (D1.prod * n0 ^ 2)) ≤ p0 ^ 3 * (X + Y + Z) ^ 3 :=
            Nat.mul_le_mul_left _ hamgm
          have hd : p0 ^ 3 * (X + Y + Z) ^ 3 = (p0 * (X + Y + Z)) ^ 3 := (Nat.mul_pow p0 (X + Y + Z) 3).symm
          rw [hd] at hc
          exact Nat.le_trans ha (Nat.le_trans hb hc)
        have hlin : p0 * S3 + D1_gt1.length * n0 ≤ p0 * (X + Y + Z) :=
          le_of_pow_three_le hpow_lb
        have hD0_sum : (D0.map (fun d => n0 / d)).sum = X + Y + Z := by
          simp only [hD0_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          omega
        rw [hD0_sum]
        have hadd : p0 * S3 + D1_gt1.length * n0 + D1_eq1.length * n0 ≤
            p0 * (X + Y + Z) + (D1.map (fun d => n0 / d)).sum :=
          Nat.add_le_add hlin hD1_sum_lb
        have ht_eq : D1_gt1.length * n0 + D1_eq1.length * n0 = t * n0 := by
          rw [← Nat.add_mul, show D1_gt1.length + D1_eq1.length = t by omega]
        rw [Nat.add_assoc, ht_eq] at hadd
        exact hadd
    | [] => simp at hm0_3
    | [_] => simp at hm0_3
    | [_, _] => simp at hm0_3
    | _ :: _ :: _ :: _ :: _ => simp at hm0_3
  · -- Case 2: m0 ≥ 4
    have hm0_ge4 : 4 ≤ D0.length := by omega
    -- Suffices to show: p0 * S3 + (2 * (D0.length - 3) + 9) * n0 ≤ p0 * sum_{D0} (n0 / d)
    have hreduce : p0 * S3 + (2 * (D0.length - 3) + 9) * n0 ≤
        p0 * (D0.map (fun d => n0 / d)).sum →
        p0 * S3 + t * n0 ≤
        p0 * (D0.map (fun d => n0 / d)).sum + (D1.map (fun d => n0 / d)).sum := by
      intro hcore
      have h1 : p0 * S3 + (2 * (D0.length - 3) + 9) * n0 + D1_eq1.length * n0 ≤
          p0 * (D0.map (fun d => n0 / d)).sum + (D1.map (fun d => n0 / d)).sum :=
        Nat.add_le_add hcore hD1_sum_lb
      have h2 : t ≤ 2 * (D0.length - 3) + 9 + D1_eq1.length := by omega
      have h3 : t * n0 ≤ (2 * (D0.length - 3) + 9) * n0 + D1_eq1.length * n0 := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right n0 h2
      omega
    apply hreduce
    by_cases hm0_le9 : D0.length ≤ 9
    · -- Subcase 2a: 4 ≤ m0 ≤ 9 => d_min^4 ≤ n0 => d_min ≤ 121632
      have hne : D0 ≠ [] := by intro h; rw [h] at hm0_ge4; simp at hm0_ge4
      obtain ⟨dmin, hdmin_mem, hdmin_pow⟩ := exists_min_le_pow hne
      have hdmin_pos : 0 < dmin := hD0_pos dmin hdmin_mem
      have hD0_prod_le : D0.prod ≤ n0 := Nat.le_of_dvd (by decide) hD0_dvd
      have hdmin_pow4 : dmin ^ 4 ≤ n0 := by
        have h1 : dmin ^ 4 ≤ dmin ^ D0.length := Nat.pow_le_pow_right hdmin_pos hm0_ge4
        exact Nat.le_trans h1 (Nat.le_trans hdmin_pow hD0_prod_le)
      have hdmin_le : dmin ≤ 121632 := by
        apply Classical.byContradiction
        intro hgt
        have h1 : 121633 ≤ dmin := by omega
        have h2 : 121633 ^ 4 ≤ dmin ^ 4 := Nat.pow_le_pow_left h1 4
        have h3 := dmin_pow4_bound
        omega
      have hdmin_dvd : dmin ∣ n0 := Nat.dvd_trans (dvd_list_prod hdmin_mem) hD0_dvd
      have hterm_le : n0 / dmin ≤ (D0.map (fun d => n0 / d)).sum :=
        sum_ge_mem (List.mem_map.mpr ⟨dmin, hdmin_mem, rfl⟩)
      have hmul_lb : 121632 * (p0 * S3 + 21 * n0) ≤ 121632 * (p0 * (D0.map (fun d => n0 / d)).sum) := by
        calc 121632 * (p0 * S3 + 21 * n0)
            ≤ p0 * n0 := case2a_arith
          _ = p0 * (dmin * (n0 / dmin)) := by rw [Nat.mul_div_cancel' hdmin_dvd]
          _ = dmin * (p0 * (n0 / dmin)) := by ac_rfl
          _ ≤ 121632 * (p0 * (n0 / dmin)) := Nat.mul_le_mul_right _ hdmin_le
          _ ≤ 121632 * (p0 * (D0.map (fun d => n0 / d)).sum) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left p0 hterm_le)
      have h21 : p0 * S3 + 21 * n0 ≤ p0 * (D0.map (fun d => n0 / d)).sum :=
        Nat.le_of_mul_le_mul_left hmul_lb (by decide)
      have hcoeff : 2 * (D0.length - 3) + 9 ≤ 21 := by omega
      have hn : (2 * (D0.length - 3) + 9) * n0 ≤ 21 * n0 := Nat.mul_le_mul_right n0 hcoeff
      omega
    · -- Subcase 2b: m0 ≥ 10 => at least (m0 - 9) entries of D0 equal 1
      let D0_gt1 := D0.filter (fun x => decide (1 < x))
      let D0_eq1 := D0.filter (fun x => decide (x = 1))
      have hD0_split : D0_eq1.length + D0_gt1.length = D0.length := by
        have h1 := filter_length_add_not (fun x => decide (x = 1)) D0
        have h2 : D0.filter (fun x => !decide (x = 1)) = D0_gt1 := by
          apply List.filter_congr
          intro x hx
          have hxpos := hD0_pos x hx
          by_cases hx1 : x = 1
          · subst hx1; simp
          · have hgt : 1 < x := by omega
            simp [hx1, hgt]
        rw [← h2]; exact h1
      have hr0_le9 : D0_gt1.length ≤ 9 := by
        apply count_gt_one_le_9
        · intro x hx; exact of_decide_eq_true (List.mem_filter.mp hx).2
        · rw [prod_filter_gt1_eq D0 hD0_pos]; exact hD0_dvd
      have hD0_sum_lb : D0_eq1.length * n0 ≤ (D0.map (fun d => n0 / d)).sum :=
        sum_div_ge_count_eq_one D0
      have hc1_ge : D0.length - 9 ≤ D0_eq1.length := by omega
      have hlin : 2 * (D0.length - 3) + 13 ≤ (D0.length - 9) * p0 := by
        have hp0_big : 27 ≤ p0 := by decide
        have h1 : (D0.length - 9) * 27 ≤ (D0.length - 9) * p0 :=
          Nat.mul_le_mul_left _ hp0_big
        omega
      calc p0 * S3 + (2 * (D0.length - 3) + 9) * n0
          ≤ 4 * n0 + (2 * (D0.length - 3) + 9) * n0 := Nat.add_le_add_right p0_S3_lt_4n0 _
        _ = (2 * (D0.length - 3) + 13) * n0 := by rw [← Nat.add_mul]; congr 1; omega
        _ ≤ ((D0.length - 9) * p0) * n0 := Nat.mul_le_mul_right n0 hlin
        _ = p0 * ((D0.length - 9) * n0) := by ac_rfl
        _ ≤ p0 * (D0_eq1.length * n0) := Nat.mul_le_mul_left p0 (Nat.mul_le_mul_right n0 hc1_ge)
        _ ≤ p0 * (D0.map (fun d => n0 / d)).sum := Nat.mul_le_mul_left p0 hD0_sum_lb

/-! ### Candidate Properties for `C1 t` and `C2 t` -/

theorem pairwise_le_append_replicate {a b c p t : Nat}
    (hap : a ≤ p) (hpb : p ≤ b) (hbc : b ≤ c) :
    ([a] ++ List.replicate t p ++ [b, c]).Pairwise (· ≤ ·) := by
  have hrep : (List.replicate t p).Pairwise (· ≤ ·) := by
    induction t with
    | zero => simp
    | succ t ih =>
      simp only [List.replicate_succ, List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih⟩
      rw [List.mem_replicate] at hy
      omega
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨by simp, hrep, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hx
    rw [List.mem_replicate] at hy
    omega
  · simp [hbc]
  · intro x hx y hy
    simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hx with rfl | ⟨_, rfl⟩
    · rcases hy with rfl | rfl <;> omega
    · rcases hy with rfl | rfl <;> omega

theorem C1_admissible (t : Nat) : IsAdmissible (Nk t) (t + 3) (C1 t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [C1]
  · intro x hx
    simp only [C1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hx
    rcases hx with (rfl | ⟨_, rfl⟩) | rfl | rfl <;> decide
  · exact pairwise_le_append_replicate (by decide) (by decide) (by decide)
  · simp only [C1, Nk, List.prod_append, List.prod_cons, List.prod_nil, list_prod_replicate,
      Nat.mul_one]
    have hB1 : B1a * (B1b * B1c) = n0 := by decide
    rw [← hB1]; ac_rfl

theorem C2_admissible (t : Nat) : IsAdmissible (Nk t) (t + 3) (C2 t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [C2]
  · intro x hx
    simp only [C2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hx
    rcases hx with (rfl | ⟨_, rfl⟩) | rfl | rfl <;> decide
  · exact pairwise_le_append_replicate (by decide) (by decide) (by decide)
  · simp only [C2, Nk, List.prod_append, List.prod_cons, List.prod_nil, list_prod_replicate,
      Nat.mul_one]
    have hB2 : B2a * (B2b * B2c) = n0 := by decide
    rw [← hB2]; ac_rfl

theorem C1_ne_C2 (t : Nat) : C1 t ≠ C2 t := by
  intro h
  have := congrArg List.head? h
  simp [C1, C2, B1a, B2a] at this

theorem halfSurface_C_eq {a b c : Nat} (hprod : a * b * c = n0)
    (hs3 : a * b + b * c + c * a = S3) (t : Nat) (ht : 1 ≤ t) :
    halfSurfaceExact ([a] ++ List.replicate t p0 ++ [b, c]) =
      p0 ^ (t - 1) * (p0 * S3 + t * n0) := by
  rw [halfSurfaceExact_append, halfSurfaceExact_append]
  simp only [halfSurfaceExact, List.prod_append, List.prod_cons, List.prod_nil,
    list_prod_replicate, halfSurfaceExact_replicate, Nat.mul_zero, Nat.add_zero,
    Nat.mul_one, Nat.one_mul]
  have hp0_pow : p0 ^ t = p0 ^ (t - 1) * p0 := by
    cases t with
    | zero => omega
    | succ t' => simp [Nat.pow_succ]
  rw [← hprod, ← hs3]
  have h1 : (p0 ^ t + a * (t * p0 ^ (t - 1))) * (b * c) + a * p0 ^ t * (c + b) =
      p0 ^ t * (a * b + b * c + c * a) + t * p0 ^ (t - 1) * (a * b * c) := by
    simp only [Nat.add_mul, Nat.mul_add]
    have e1 : p0 ^ t * (b * c) = p0 ^ t * (b * c) := rfl
    have e2 : a * (t * p0 ^ (t - 1)) * (b * c) = t * p0 ^ (t - 1) * (a * b * c) := by ac_rfl
    have e3 : a * p0 ^ t * c = p0 ^ t * (c * a) := by ac_rfl
    have e4 : a * p0 ^ t * b = p0 ^ t * (a * b) := by ac_rfl
    rw [e2, e3, e4]; omega
  rw [h1, hp0_pow]
  have h2 : p0 ^ (t - 1) * p0 * (a * b + b * c + c * a) + t * p0 ^ (t - 1) * (a * b * c) =
      p0 ^ (t - 1) * (p0 * (a * b + b * c + c * a) + t * (a * b * c)) := by
    have e1 : p0 ^ (t - 1) * p0 * (a * b + b * c + c * a) =
        p0 ^ (t - 1) * (p0 * (a * b + b * c + c * a)) := by ac_rfl
    have e2 : t * p0 ^ (t - 1) * (a * b * c) = p0 ^ (t - 1) * (t * (a * b * c)) := by ac_rfl
    rw [e1, e2, ← Nat.mul_add]
  exact h2

theorem C1_isMinimizer (t : Nat) : IsMinimizer (Nk t) (t + 3) (C1 t) := by
  refine ⟨C1_admissible t, fun e ⟨helen, hepos, _, hevol⟩ => ?_⟩
  cases t with
  | zero =>
    match heq : e with
    | [x, y, z] =>
      have hx : 0 < x := hepos x (by simp)
      have hy : 0 < y := hepos y (by simp)
      have hz : 0 < z := hepos z (by simp)
      have hxyz : x * y * z = n0 := by
        simp only [Nk, Nat.pow_zero, Nat.one_mul, List.prod_cons, List.prod_nil,
          Nat.mul_one] at hevol
        rw [Nat.mul_assoc]; exact hevol
      have hhs_e : halfSurfaceExact [x, y, z] = x * y + y * z + z * x := by
        simp only [halfSurfaceExact, List.prod_cons, List.prod_nil, Nat.mul_one,
          Nat.mul_zero, Nat.add_zero, Nat.mul_add]
        have hxz : x * z = z * x := Nat.mul_comm x z
        omega
      have hhs_c : halfSurfaceExact (C1 0) = S3 := by decide
      rw [hhs_c, hhs_e]
      exact lower_bound_boxes3_any hx hy hz hxyz
    | [] => simp at helen
    | [_] => simp at helen
    | [_, _] => simp at helen
    | _ :: _ :: _ :: _ :: _ => simp at helen
  | succ t' =>
    have hC1 : halfSurfaceExact (C1 (t' + 1)) =
        p0 ^ t' * (p0 * S3 + (t' + 1) * n0) := by
      simpa [C1] using halfSurface_C_eq (a := B1a) (b := B1b) (c := B1c)
        (by decide) (by decide) (t' + 1) (by omega)
    rw [hC1]
    exact lower_bound_Nk_lift (t' + 1) (by omega) e helen hepos hevol

theorem C2_isMinimizer (t : Nat) : IsMinimizer (Nk t) (t + 3) (C2 t) := by
  refine ⟨C2_admissible t, fun e ⟨helen, hepos, _, hevol⟩ => ?_⟩
  cases t with
  | zero =>
    match heq : e with
    | [x, y, z] =>
      have hx : 0 < x := hepos x (by simp)
      have hy : 0 < y := hepos y (by simp)
      have hz : 0 < z := hepos z (by simp)
      have hxyz : x * y * z = n0 := by
        simp only [Nk, Nat.pow_zero, Nat.one_mul, List.prod_cons, List.prod_nil,
          Nat.mul_one] at hevol
        rw [Nat.mul_assoc]; exact hevol
      have hhs_e : halfSurfaceExact [x, y, z] = x * y + y * z + z * x := by
        simp only [halfSurfaceExact, List.prod_cons, List.prod_nil, Nat.mul_one,
          Nat.mul_zero, Nat.add_zero, Nat.mul_add]
        have hxz : x * z = z * x := Nat.mul_comm x z
        omega
      have hhs_c : halfSurfaceExact (C2 0) = S3 := by decide
      rw [hhs_c, hhs_e]
      exact lower_bound_boxes3_any hx hy hz hxyz
    | [] => simp at helen
    | [_] => simp at helen
    | [_, _] => simp at helen
    | _ :: _ :: _ :: _ :: _ => simp at helen
  | succ t' =>
    have hC2 : halfSurfaceExact (C2 (t' + 1)) =
        p0 ^ t' * (p0 * S3 + (t' + 1) * n0) := by
      simpa [C2] using halfSurface_C_eq (a := B2a) (b := B2b) (c := B2c)
        (by decide) (by decide) (t' + 1) (by omega)
    rw [hC2]
    exact lower_bound_Nk_lift (t' + 1) (by omega) e helen hepos hevol

/-- **Main Theorem 1**: For EVERY dimension `k ≥ 3`, uniqueness FAILS! -/
theorem main_all_dimensions (k : Nat) (hk : 3 ≤ k) : ¬ UniqueMinBoxInDim k := by
  intro huniq
  let t := k - 3
  have hk_eq : t + 3 = k := by omega
  have hNk_pos : 1 ≤ Nk t := by
    simp only [Nk]
    have hp : 0 < p0 ^ t := Nat.pow_pos (by decide)
    have hn : 0 < n0 := by decide
    have := Nat.mul_pos hp hn
    omega
  have h1 : IsMinimizer (Nk t) k (C1 t) := hk_eq ▸ C1_isMinimizer t
  have h2 : IsMinimizer (Nk t) k (C2 t) := hk_eq ▸ C2_isMinimizer t
  exact C1_ne_C2 t (huniq (Nk t) hNk_pos (C1 t) (C2 t) h1 h2)

/-- Explicit dimension `k = 4` corollary (`N4 = 1319072817193347832748996883`). -/
theorem N4_value : p0 * n0 = 1319072817193347832748996883 := by decide
theorem S4_value : halfSurfaceExact [B1a, p0, B1b, B1c] = 885013227646862101790 := by decide

theorem counterexample_k4 :
    IsMinimizer (p0 * n0) 4 [B1a, p0, B1b, B1c] ∧
    IsMinimizer (p0 * n0) 4 [B2a, p0, B2b, B2c] ∧
    [B1a, p0, B1b, B1c] ≠ [B2a, p0, B2b, B2c] := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [C1, Nk] using C1_isMinimizer 1
  · simpa [C2, Nk] using C2_isMinimizer 1
  · decide

/-! ## Section 5: Main Theorem 2 — Prime-Power Scaling & Infinitely Many Volumes in Every `k ≥ 3` -/

theorem prime_not_dvd_of_gt_halfSurface {n k q : Nat} {d : List Nat}
    (hk : 2 ≤ k) (hadm : IsAdmissible n k d) (hq : IsPrime q)
    (hgt : halfSurfaceExact d < q) : ¬ q ∣ n := by
  obtain ⟨hlen, hpos, _, hprod⟩ := hadm
  intro hqn
  rw [← hprod] at hqn
  obtain ⟨x, hx_mem, hqx⟩ := prime_dvd_list_prod hq hqn
  obtain ⟨L₁, L₂, rfl⟩ := split_mem_list hx_mem
  have hother : (L₁ ++ L₂) ≠ [] := by
    intro hnil
    have hlen1 : (L₁ ++ x :: L₂).length = 1 := by
      have : L₁.length + L₂.length = 0 := by
        have := congrArg List.length hnil; simpa using this
      simp only [List.length_append, List.length_cons]; omega
    omega
  -- Pick any element y ∈ L₁ ++ L₂; then x ∣ d.prod / y, so q ≤ d.prod / y ≤ halfSurfaceDiv d
  cases hL : L₁ ++ L₂ with
  | nil => exact absurd hL hother
  | cons y ys =>
    have hy_mem : y ∈ L₁ ++ x :: L₂ := by
      have : y ∈ L₁ ++ L₂ := by rw [hL]; simp
      simp only [List.mem_append, List.mem_cons] at this ⊢
      rcases this with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
    have hxy_dvd : x * y ∣ (L₁ ++ x :: L₂).prod := by
      have hy_dvd : y ∣ (L₁ ++ L₂).prod := by rw [hL]; exact Nat.dvd_mul_right y ys.prod
      obtain ⟨r, hr⟩ := hy_dvd
      refine ⟨r, ?_⟩
      simp only [List.prod_append, List.prod_cons] at hr ⊢
      rw [show L₁.prod * (x * L₂.prod) = x * (L₁.prod * L₂.prod) by ac_rfl, hr]; ac_rfl
    have hy_pos : 0 < y := hpos y hy_mem
    have hx_dvd_div : x ∣ (L₁ ++ x :: L₂).prod / y := by
      obtain ⟨r, hr⟩ := hxy_dvd
      refine ⟨r, ?_⟩
      rw [hr, show x * y * r = y * (x * r) by ac_rfl, Nat.mul_div_cancel_left _ hy_pos]
    have hdiv_pos : 0 < (L₁ ++ x :: L₂).prod / y := by
      have hx_pos : 0 < x := hpos x (by simp)
      obtain ⟨r, hr⟩ := hxy_dvd
      have hr_pos : 0 < r := by
        have hp := list_prod_pos hpos
        rcases Nat.eq_zero_or_pos r with rfl | h
        · rw [hr] at hp; simp at hp
        · exact h
      rw [hr, show x * y * r = y * (x * r) by ac_rfl, Nat.mul_div_cancel_left _ hy_pos]
      exact Nat.mul_pos hx_pos hr_pos
    have hq_le_div : q ≤ (L₁ ++ x :: L₂).prod / y :=
      Nat.le_of_dvd hdiv_pos (Nat.dvd_trans hqx hx_dvd_div)
    have hdiv_le_hs : (L₁ ++ x :: L₂).prod / y ≤ halfSurfaceExact (L₁ ++ x :: L₂) := by
      rw [halfSurfaceExact_eq_halfSurfaceDiv _ hpos, halfSurfaceDiv]
      exact sum_ge_mem (List.mem_map.mpr ⟨y, hy_mem, rfl⟩)
    omega

theorem all_eq_one_of_sum_eq_length {L : List Nat}
    (hge : ∀ x ∈ L, 1 ≤ x) (hsum : L.sum = L.length) : ∀ x ∈ L, x = 1 := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    simp only [List.sum_cons, List.length_cons] at hsum
    have ha : 1 ≤ a := hge a (by simp)
    have has_ge : ∀ x ∈ as, 1 ≤ x := fun x hx => hge x (by simp [hx])
    have has_lb : as.length ≤ as.sum := by
      clear ih hsum ha a hge
      induction as with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.length_cons, List.sum_cons]
        have hb := has_ge b (by simp)
        have := ihb (fun x hx => has_ge x (by simp [hx]))
        omega
    have ha1 : a = 1 := by omega
    have hsum' : as.sum = as.length := by omega
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ha1
    · exact ih has_ge hsum' x hmem

theorem pairwise_le_map_mul (q : Nat) {d : List Nat} (h : d.Pairwise (· ≤ ·)) :
    (d.map (q * ·)).Pairwise (· ≤ ·) := by
  induction d with
  | nil => simp
  | cons x xs ih =>
    simp only [List.pairwise_cons] at h
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih h.2⟩
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact Nat.mul_le_mul_left q (h.1 z hz)

theorem prod_map_mul_left (q : Nat) (d : List Nat) :
    (d.map (q * ·)).prod = q ^ d.length * d.prod :=
  prod_map_mul q d

theorem map_mul_inj {q : Nat} (hq : 0 < q) {d₁ d₂ : List Nat}
    (h : d₁.map (q * ·) = d₂.map (q * ·)) : d₁ = d₂ := by
  induction d₁ generalizing d₂ with
  | nil =>
    cases d₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases d₂ with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Nat.eq_of_mul_eq_mul_left hq h.1, ih h.2]

def insSorted (a : Nat) : List Nat → List Nat
  | [] => [a]
  | x :: xs => if a ≤ x then a :: x :: xs else x :: insSorted a xs

theorem insSorted_props (a : Nat) (S : List Nat) (hS : S.Pairwise (· ≤ ·)) :
    (insSorted a S).length = S.length + 1 ∧
    (insSorted a S).prod = a * S.prod ∧
    halfSurfaceExact (insSorted a S) = S.prod + a * halfSurfaceExact S ∧
    (∀ z, z ∈ insSorted a S ↔ z = a ∨ z ∈ S) ∧
    (insSorted a S).Pairwise (· ≤ ·) := by
  induction S with
  | nil =>
    simp [insSorted, halfSurfaceExact]
  | cons x xs ih =>
    simp only [List.pairwise_cons] at hS
    simp only [insSorted]
    by_cases hax : a ≤ x
    · simp only [hax, ite_true]
      refine ⟨rfl, rfl, rfl, fun _ => List.mem_cons, ?_⟩
      simp only [List.pairwise_cons]
      refine ⟨?_, hS.1, hS.2⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hmem
      · exact hax
      · exact Nat.le_trans hax (hS.1 y hmem)
    · simp only [hax, ite_false]
      obtain ⟨ih_len, ih_prod, ih_hs, ih_mem, ih_pw⟩ := ih hS.2
      refine ⟨by simp [ih_len], ?_, ?_, ?_, ?_⟩
      · simp only [List.prod_cons, ih_prod]; ac_rfl
      · simp only [halfSurfaceExact, ih_prod, ih_hs, List.prod_cons, Nat.mul_add]
        have h1 : x * (a * halfSurfaceExact xs) = a * (x * halfSurfaceExact xs) := by ac_rfl
        rw [h1]; omega
      · intro z
        simp only [List.mem_cons, ih_mem]
        constructor
        · intro h
          rcases h with rfl | rfl | hmem
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hmem)
        · intro h
          rcases h with rfl | rfl | hmem
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hmem)
      · simp only [List.pairwise_cons]
        refine ⟨fun y hy => ?_, ih_pw⟩
        rcases (ih_mem y).mp hy with rfl | hmem
        · omega
        · exact hS.1 y hmem

theorem insert_sorted_exists (L : List Nat) :
    ∃ S : List Nat, S.length = L.length ∧ S.prod = L.prod ∧
      halfSurfaceExact S = halfSurfaceExact L ∧
      (∀ x ∈ S, x ∈ L) ∧ (∀ x ∈ L, x ∈ S) ∧ S.Pairwise (· ≤ ·) := by
  induction L with
  | nil => exact ⟨[], by simp, by simp, by simp, by simp, by simp, by simp⟩
  | cons a as ih =>
    obtain ⟨S, hlen, hprod, hhs, hSL, hLS, hpw⟩ := ih
    obtain ⟨i_len, i_prod, i_hs, i_mem, i_pw⟩ := insSorted_props a S hpw
    refine ⟨insSorted a S, ?_, ?_, ?_, ?_, ?_, i_pw⟩
    · simp [i_len, hlen]
    · simp [i_prod, hprod]
    · simp [i_hs, hprod, hhs, halfSurfaceExact]
    · intro z hz
      rcases (i_mem z).mp hz with rfl | hmem
      · simp
      · exact List.mem_cons_of_mem a (hSL z hmem)
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hmem
      · exact (i_mem z).mpr (Or.inl rfl)
      · exact (i_mem z).mpr (Or.inr (hLS z hmem))

/-- **Prime-Power Scaling Theorem**: For ANY dimension `k ≥ 2`, ANY volume `n` with
    minimizer `d₁` and ANY prime `q > halfSurfaceExact d₁`, `q • d₁` is a minimizer
    for volume `q^k * n`! -/
theorem prime_power_minimizer_lift {n k q : Nat} {d₁ : List Nat}
    (hk : 2 ≤ k) (hmin : IsMinimizer n k d₁) (hq : IsPrime q)
    (hgt : halfSurfaceExact d₁ < q) :
    IsMinimizer (q ^ k * n) k (d₁.map (q * ·)) := by
  have hq0 : 0 < q := by have := hq.1; omega
  have hqn : ¬ q ∣ n := prime_not_dvd_of_gt_halfSurface hk hmin.1 hq hgt
  obtain ⟨⟨hd_len, hd_pos, hd_pw, hd_prod⟩, hd_min⟩ := hmin
  refine ⟨⟨by simp [hd_len], ?_, pairwise_le_map_mul q hd_pw, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Nat.mul_pos hq0 (hd_pos y hy)
  · rw [prod_map_mul, hd_len, hd_prod]
  · intro E ⟨hE_len, hE_pos, _, hE_prod⟩
    rw [halfSurfaceExact_map_mul, hd_len]
    obtain ⟨L, hE_eq, hL_prop, hE_prod_fac⟩ := factor_list_prime q hq E hE_pos
    have hL_len : L.length = k := by
      have := congrArg List.length hE_eq; simp only [List.length_map] at this; omega
    have hL_nd : ¬ q ∣ (L.map Prod.snd).prod := by
      apply prime_not_dvd_prod hq
      intro x hx
      obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hx
      exact (hL_prop ed hed).1
    have hprod_eq : q ^ (L.map Prod.fst).sum * (L.map Prod.snd).prod = q ^ k * n := by
      rw [← hE_prod_fac, hE_prod]
    obtain ⟨hsum_e, hprod_d⟩ := prime_pow_mul_inj hq hL_nd hqn hprod_eq
    by_cases hall1 : ∀ ed ∈ L, 1 ≤ ed.1
    · -- Case A: every exponent e_i ≥ 1, so every e_i = 1
      have he1 : ∀ e ∈ L.map Prod.fst, e = 1 :=
        all_eq_one_of_sum_eq_length
          (fun e he => by obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp he; exact hall1 ed hed)
          (by simp [hsum_e, hL_len])
      have hE_scaled : E = (L.map Prod.snd).map (q * ·) := by
        rw [hE_eq, List.map_map]
        apply List.map_congr_left
        intro ed hed
        have hed1 : ed.1 = 1 := he1 ed.1 (List.mem_map.mpr ⟨ed, hed, rfl⟩)
        simp [hed1]
      rw [hE_scaled, halfSurfaceExact_map_mul, List.length_map, hL_len]
      apply Nat.mul_le_mul_left (q ^ (k - 1))
      -- Sort L.map Prod.snd to apply hd_min
      obtain ⟨S, hS_len, hS_prod, hS_hs, hS_sub, _, hS_pw⟩ := insert_sorted_exists (L.map Prod.snd)
      rw [← hS_hs]
      apply hd_min S
      refine ⟨by rw [hS_len, List.length_map, hL_len], ?_, hS_pw, by rw [hS_prod, hprod_d]⟩
      intro x hx
      obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp (hS_sub x hx)
      exact (hL_prop ed hed).2
    · -- Case B: some exponent e_{i0} = 0 => that face area is ≥ q^k > q^(k-1) * halfSurfaceExact d₁
      have hex0 : ∃ ed ∈ L, ed.1 = 0 := by
        apply Classical.byContradiction
        intro hnot
        apply hall1
        intro ed hed
        apply Classical.byContradiction
        intro hlt
        exact hnot ⟨ed, hed, by omega⟩
      obtain ⟨⟨e0, d0⟩, hed0_mem, he0⟩ := hex0
      simp only at he0
      subst he0
      have hd0_mem_E : d0 ∈ E := by
        rw [hE_eq]
        exact List.mem_map.mpr ⟨(0, d0), hed0_mem, by simp⟩
      have hd0_dvd_n : d0 ∣ n := by
        rw [← hprod_d]
        exact dvd_list_prod (List.mem_map.mpr ⟨(0, d0), hed0_mem, rfl⟩)
      have hn_pos : 0 < n := by
        rw [← hd_prod]; exact list_prod_pos hd_pos
      have hd0_pos : 0 < d0 := (hL_prop (0, d0) hed0_mem).2
      have hdiv_ge_qk : q ^ k ≤ E.prod / d0 := by
        rw [hE_prod, Nat.mul_div_assoc _ hd0_dvd_n]
        have hnd0 : 1 ≤ n / d0 := by
          obtain ⟨r, hr⟩ := hd0_dvd_n
          have hr_pos : 0 < r := by
            rcases Nat.eq_zero_or_pos r with rfl | h
            · simp at hr; omega
            · exact h
          rw [hr, Nat.mul_div_cancel_left r hd0_pos]; exact hr_pos
        calc q ^ k = q ^ k * 1 := (Nat.mul_one _).symm
          _ ≤ q ^ k * (n / d0) := Nat.mul_le_mul_left _ hnd0
      have hqk_eq : q ^ k = q ^ (k - 1) * q := by
        cases k with
        | zero => omega
        | succ k' => simp [Nat.pow_succ]
      have hhs_ge : E.prod / d0 ≤ halfSurfaceExact E := by
        rw [halfSurfaceExact_eq_halfSurfaceDiv E hE_pos, halfSurfaceDiv]
        exact sum_ge_mem (List.mem_map.mpr ⟨d0, hd0_mem_E, rfl⟩)
      calc q ^ (k - 1) * halfSurfaceExact d₁
          ≤ q ^ (k - 1) * q := Nat.mul_le_mul_left _ (Nat.le_of_lt hgt)
        _ = q ^ k := hqk_eq.symm
        _ ≤ E.prod / d0 := hdiv_ge_qk
        _ ≤ halfSurfaceExact E := hhs_ge

/-- **Main Theorem 2**: For EVERY dimension `k ≥ 3` and EVERY bound `M`,
    there exists a volume `n ≥ M` admitting TWO DISTINCT sorted global
    minimum-surface integral `k`-boxes! -/
theorem rotge_tenenbaum_infinitely_many_all_k (k : Nat) (hk : 3 ≤ k) (M : Nat) :
    ∃ n d₁ d₂, M ≤ n ∧ IsMinimizer n k d₁ ∧ IsMinimizer n k d₂ ∧ d₁ ≠ d₂ := by
  let t := k - 3
  have hk_eq : t + 3 = k := by omega
  have h1 : IsMinimizer (Nk t) k (C1 t) := hk_eq ▸ C1_isMinimizer t
  have h2 : IsMinimizer (Nk t) k (C2 t) := hk_eq ▸ C2_isMinimizer t
  have hS_eq : halfSurfaceExact (C1 t) = halfSurfaceExact (C2 t) :=
    Nat.le_antisymm (h1.2 (C2 t) h2.1) (h2.2 (C1 t) h1.1)
  let B := max M (halfSurfaceExact (C1 t))
  obtain ⟨q, hq_prime, hq_gt⟩ := exists_prime_gt B
  have hq_gt_M : M < q := Nat.lt_of_le_of_lt (Nat.le_max_left M _) hq_gt
  have hq_gt_S1 : halfSurfaceExact (C1 t) < q := Nat.lt_of_le_of_lt (Nat.le_max_right M _) hq_gt
  have hq_gt_S2 : halfSurfaceExact (C2 t) < q := hS_eq ▸ hq_gt_S1
  have hq0 : 0 < q := by have := hq_prime.1; omega
  have hNk_pos : 1 ≤ Nk t := by
    simp only [Nk]
    have := Nat.mul_pos (Nat.pow_pos (a := p0) (n := t) (by decide)) (by decide : 0 < n0)
    omega
  refine ⟨q ^ k * Nk t, (C1 t).map (q * ·), (C2 t).map (q * ·), ?_, ?_, ?_, ?_⟩
  · have hq_le_qk : q ≤ q ^ k := by
      calc q = q ^ 1 := (Nat.pow_one q).symm
        _ ≤ q ^ k := Nat.pow_le_pow_right hq0 (by omega)
    calc M ≤ q := Nat.le_of_lt hq_gt_M
      _ ≤ q ^ k := hq_le_qk
      _ = q ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ q ^ k * Nk t := Nat.mul_le_mul_left _ hNk_pos
  · exact prime_power_minimizer_lift (by omega) h1 hq_prime hq_gt_S1
  · exact prime_power_minimizer_lift (by omega) h2 hq_prime hq_gt_S2
  · intro heq
    exact C1_ne_C2 t (map_mul_inj hq0 heq)

#print axioms main_all_dimensions
#print axioms counterexample_k4
#print axioms rotge_tenenbaum_infinitely_many_all_k

end RotgeTenenbaumAllKInfinite
