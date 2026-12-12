import OMAReductions.R_mo_373083_R1
import Mathlib.Algebra.Polynomial.Coeff


namespace OMA.P_mo_373083

open OMA.S_mo_373083 Polynomial
open scoped BigOperators

/-! ### Section 1: Algebraic properties of `revPoly` -/

private lemma coeff_revPoly (r : ℕ) (p : Polynomial ℤ) (k : ℕ) :
    (revPoly r p).coeff k = if k ≤ r then p.coeff (r - k) else 0 := by
  unfold revPoly
  rw [finsetSum_coeff]
  by_cases hk : k ≤ r
  · rw [if_pos hk]
    rw [Finset.sum_eq_single k]
    · simp [coeff_X_pow]
    · intro b _ hbk
      simp [coeff_X_pow, Ne.symm hbk]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro b hb
    have hbr : b < r + 1 := Finset.mem_range.mp hb
    have hne : b ≠ k := by omega
    simp [coeff_X_pow, Ne.symm hne]

private lemma revPoly_zero (r : ℕ) : revPoly r 0 = 0 := by
  ext k
  simp [coeff_revPoly]

private lemma revPoly_add (r : ℕ) (p q : Polynomial ℤ) :
    revPoly r (p + q) = revPoly r p + revPoly r q := by
  ext k
  by_cases hk : k ≤ r <;> simp [coeff_revPoly, hk]

private lemma revPoly_neg (r : ℕ) (p : Polynomial ℤ) :
    revPoly r (-p) = -revPoly r p := by
  ext k
  by_cases hk : k ≤ r <;> simp [coeff_revPoly, hk]

private lemma revPoly_sum {ι : Type*} (s : Finset ι) (r : ℕ) (f : ι → Polynomial ℤ) :
    revPoly r (∑ i ∈ s, f i) = ∑ i ∈ s, revPoly r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [revPoly_zero]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, revPoly_add, ih, Finset.sum_insert ha]

private lemma revPoly_revPoly (r : ℕ) (p : Polynomial ℤ)
    (hdeg : ∀ k, r < k → p.coeff k = 0) :
    revPoly r (revPoly r p) = p := by
  ext k
  by_cases hk : k ≤ r
  · rw [coeff_revPoly, if_pos hk, coeff_revPoly, if_pos (by omega)]
    have hsub : r - (r - k) = k := by omega
    rw [hsub]
  · rw [coeff_revPoly, if_neg hk]
    exact (hdeg k (by omega)).symm

private lemma coeff_revPoly_gt (r : ℕ) (p : Polynomial ℤ) (k : ℕ) (hk : r < k) :
    (revPoly r p).coeff k = 0 := by
  rw [coeff_revPoly, if_neg (by omega)]

private lemma coeff_mul_gt {r1 r2 : ℕ} {p q : Polynomial ℤ}
    (hp : ∀ k, r1 < k → p.coeff k = 0) (hq : ∀ k, r2 < k → q.coeff k = 0)
    (k : ℕ) (hk : r1 + r2 < k) :
    (p * q).coeff k = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : r1 < x.1
  · rw [hp x.1 h1, zero_mul]
  · have h2 : r2 < x.2 := by omega
    rw [hq x.2 h2, mul_zero]

private lemma revPoly_mul (r1 r2 : ℕ) (p q : Polynomial ℤ)
    (hp : ∀ k, r1 < k → p.coeff k = 0) (hq : ∀ k, r2 < k → q.coeff k = 0) :
    revPoly (r1 + r2) (p * q) = revPoly r1 p * revPoly r2 q := by
  ext k
  by_cases hk : k ≤ r1 + r2
  · rw [coeff_revPoly, if_pos hk, coeff_mul, coeff_mul]
    set S1 := (Finset.HasAntidiagonal.antidiagonal (r1 + r2 - k)).filter (fun x : ℕ × ℕ => x.1 ≤ r1 ∧ x.2 ≤ r2)
    set S2 := (Finset.HasAntidiagonal.antidiagonal k).filter (fun y : ℕ × ℕ => y.1 ≤ r1 ∧ y.2 ≤ r2)
    have hL : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (r1 + r2 - k), p.coeff x.1 * q.coeff x.2 =
        ∑ x ∈ S1, p.coeff x.1 * q.coeff x.2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal (r1 + r2 - k))
        (fun x : ℕ × ℕ => x.1 ≤ r1 ∧ x.2 ≤ r2)]
      have hzero : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (r1 + r2 - k)).filter
          (fun x : ℕ × ℕ => ¬ (x.1 ≤ r1 ∧ x.2 ≤ r2)), p.coeff x.1 * q.coeff x.2 = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_filter] at hx
        by_cases h1 : x.1 ≤ r1
        · have h2 : r2 < x.2 := by omega
          rw [hq x.2 h2, mul_zero]
        · rw [hp x.1 (by omega), zero_mul]
      rw [hzero, add_zero]
    have hR : ∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, (revPoly r1 p).coeff y.1 * (revPoly r2 q).coeff y.2 =
        ∑ y ∈ S2, p.coeff (r1 - y.1) * q.coeff (r2 - y.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal k)
        (fun y : ℕ × ℕ => y.1 ≤ r1 ∧ y.2 ≤ r2)]
      have hzero : ∑ y ∈ (Finset.HasAntidiagonal.antidiagonal k).filter
          (fun y : ℕ × ℕ => ¬ (y.1 ≤ r1 ∧ y.2 ≤ r2)),
          (revPoly r1 p).coeff y.1 * (revPoly r2 q).coeff y.2 = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        rw [Finset.mem_filter] at hy
        by_cases h1 : y.1 ≤ r1
        · have h2 : ¬ y.2 ≤ r2 := by omega
          rw [coeff_revPoly r2 q y.2, if_neg h2, mul_zero]
        · rw [coeff_revPoly r1 p y.1, if_neg h1, zero_mul]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [coeff_revPoly r1 p y.1, if_pos hy.2.1, coeff_revPoly r2 q y.2, if_pos hy.2.2]
    rw [hL, hR]
    apply Finset.sum_nbij' (fun x => (r1 - x.1, r2 - x.2)) (fun y => (r1 - y.1, r2 - y.2))
    · intro x hx
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro y hy
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      ext <;> dsimp <;> omega
    · intro y hy
      rw [Finset.mem_filter] at hy
      ext <;> dsimp <;> omega
    · intro x hx
      rw [Finset.mem_filter] at hx
      have h1 : r1 - (r1 - x.1) = x.1 := by omega
      have h2 : r2 - (r2 - x.2) = x.2 := by omega
      dsimp only
      rw [h1, h2]
  · rw [coeff_revPoly, if_neg hk]
    symm
    exact coeff_mul_gt (coeff_revPoly_gt r1 p) (coeff_revPoly_gt r2 q) k (by omega)

private lemma revPoly_one (r : ℕ) : revPoly r 1 = X ^ r := by
  ext k
  rw [coeff_revPoly, coeff_X_pow]
  by_cases hk : k ≤ r
  · rw [if_pos hk, coeff_one]
    by_cases heq : k = r
    · subst heq; simp
    · have hne : r - k ≠ 0 := by omega
      simp [hne, heq]
  · rw [if_neg hk, if_neg (by omega)]

private lemma coeff_X_sub_one_gt (k : ℕ) (hk : 1 < k) :
    (X - 1 : Polynomial ℤ).coeff k = 0 := by
  rw [coeff_sub, coeff_X, coeff_one, if_neg (by omega), if_neg (by omega), sub_self]

private lemma coeff_X_sub_one_pow_gt (r k : ℕ) (hk : r < k) :
    ((X - 1 : Polynomial ℤ) ^ r).coeff k = 0 := by
  induction r generalizing k with
  | zero =>
      rw [pow_zero, coeff_one, if_neg (by omega)]
  | succ m ih =>
      rw [pow_succ]
      exact coeff_mul_gt ih coeff_X_sub_one_gt k hk

private lemma revPoly_X_sub_one : revPoly 1 (X - 1) = -(X - 1) := by
  ext k
  simp only [coeff_revPoly, coeff_neg, coeff_sub, coeff_X, coeff_one]
  match k with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
      rw [if_neg (by omega)]
      simp

private lemma revPoly_X_sub_one_pow (r : ℕ) :
    revPoly r ((X - 1) ^ r) = C ((-1 : ℤ) ^ r) * (X - 1) ^ r := by
  induction r with
  | zero =>
      simp [revPoly_one]
  | succ m ih =>
      rw [pow_succ, revPoly_mul m 1 ((X - 1) ^ m) (X - 1)
        (coeff_X_sub_one_pow_gt m) coeff_X_sub_one_gt]
      rw [ih, revPoly_X_sub_one, pow_succ, map_mul, map_neg, map_one]
      ring

/-! ### Section 2: Incidence algebra & Stanley–Proudfoot KLS existence/uniqueness (Part 1) -/

private lemma rank_le_of_le {P : Type} [PartialOrder P] {ρ : P → ℕ}
    (hρ : IsGradedRank ρ) {x y : P} (h : x ≤ y) : ρ x ≤ ρ y := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (hρ x y hlt)

private lemma incConv_eq_of_eq_on {P : Type} [Fintype P] [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (f1 f2 g1 g2 : P → P → Polynomial ℤ) (x y : P)
    (hf : ∀ z, x ≤ z → z ≤ y → f1 x z = f2 x z)
    (hg : ∀ z, x ≤ z → z ≤ y → g1 z y = g2 z y) :
    incConv f1 g1 x y = incConv f2 g2 x y := by
  unfold incConv
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.mem_filter] at hz
  rw [hf z hz.2.1 hz.2.2, hg z hz.2.1 hz.2.2]

private lemma barInv_conv {P : Type} [Fintype P] [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {ρ : P → ℕ} (hρ : IsGradedRank ρ)
    (f g : P → P → Polynomial ℤ)
    (hf : ∀ a b, a ≤ b → ∀ k, ρ b - ρ a < k → (f a b).coeff k = 0)
    (hg : ∀ a b, a ≤ b → ∀ k, ρ b - ρ a < k → (g a b).coeff k = 0)
    (x y : P) :
    barInv ρ (incConv f g) x y = incConv (barInv ρ f) (barInv ρ g) x y := by
  unfold barInv incConv
  rw [revPoly_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.mem_filter] at hz
  have h1 : ρ x ≤ ρ z := rank_le_of_le hρ hz.2.1
  have h2 : ρ z ≤ ρ y := rank_le_of_le hρ hz.2.2
  have hsplit : ρ y - ρ x = (ρ z - ρ x) + (ρ y - ρ z) := by omega
  rw [hsplit]
  exact revPoly_mul (ρ z - ρ x) (ρ y - ρ z) (f x z) (g z y)
    (hf x z hz.2.1) (hg z y hz.2.2)

private lemma barInv_delta {P : Type} [PartialOrder P] [DecidableEq P]
    (ρ : P → ℕ) (x y : P) :
    barInv ρ incDelta x y = incDelta x y := by
  unfold barInv incDelta
  by_cases h : x = y
  · subst h
    simp [revPoly_one]
  · rw [if_neg h, revPoly_zero]

private lemma barInv_kernel_conv_kernel {P : Type} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {ρ : P → ℕ} {κ : P → P → Polynomial ℤ}
    (hρ : IsGradedRank ρ) (hκ : IsPKernel ρ κ)
    (x y : P) (hxy : x ≤ y) :
    incConv (barInv ρ κ) κ x y = incDelta x y := by
  have h1 : barInv ρ (incConv κ (barInv ρ κ)) x y = barInv ρ incDelta x y :=
    congrArg (revPoly (ρ y - ρ x)) (hκ.2.2 x y hxy)
  rw [barInv_delta] at h1
  rw [barInv_conv hρ κ (barInv ρ κ) hκ.2.1
    (fun a b _ k hk => coeff_revPoly_gt (ρ b - ρ a) (κ a b) k hk) x y] at h1
  rw [← h1]
  apply incConv_eq_of_eq_on
  · intro _ _ _; rfl
  · intro z _ hzy
    unfold barInv
    exact (revPoly_revPoly (ρ y - ρ z) (κ z y) (hκ.2.1 z y hzy)).symm

theorem h1_proved : OMA.R_mo_373083_R1.H1 := by
  intro P _ _ _ _ ρ κ hρ hκ x y hxy g hg_deg hg_bar
  classical
  dsimp only
  set D := ∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z ≤ y), κ x z * g z
  have hfilt_eq : Finset.univ.filter (fun z => x < z ∧ z ≤ y) =
      (Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y)).erase x := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨ne_of_gt h1, le_of_lt h1, h2⟩
    · rintro ⟨hne, h1, h2⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
  have hdeg_g : ∀ z, x < z → z ≤ y → ∀ k, ρ y - ρ z < k → (g z).coeff k = 0 := by
    intro z hxz hzy k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hg_deg z hxz hzy) hk)
  have hD_coeff : ∀ k, ρ y - ρ x < k → D.coeff k = 0 := by
    intro k hk
    dsimp only [D]
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro z hz
    rw [Finset.mem_filter] at hz
    have hxz : x < z := hz.2.1
    have hzy : z ≤ y := hz.2.2
    have hr1 := hρ x z hxz
    have hr2 := rank_le_of_le hρ hzy
    have hsplit : (ρ z - ρ x) + (ρ y - ρ z) = ρ y - ρ x := by omega
    exact coeff_mul_gt (hκ.2.1 x z (le_of_lt hxz)) (hdeg_g z hxz hzy) k (by omega)
  constructor
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hD_coeff
  · dsimp only [D]
    rw [hfilt_eq, revPoly_sum]
    have hstep1 : ∑ z ∈ (Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y)).erase x,
        revPoly (ρ y - ρ x) (κ x z * g z) =
        ∑ z ∈ (Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y)).erase x,
          ∑ w ∈ Finset.univ.filter (fun w => z ≤ w ∧ w ≤ y),
            barInv ρ κ x z * (κ z w * g w) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.mem_erase, Finset.mem_filter] at hz
      have hxz : x < z := lt_of_le_of_ne hz.2.2.1 (Ne.symm hz.1)
      have hzy : z ≤ y := hz.2.2.2
      have hr1 := hρ x z hxz
      have hr2 := rank_le_of_le hρ hzy
      have hsplit : ρ y - ρ x = (ρ z - ρ x) + (ρ y - ρ z) := by omega
      rw [hsplit, revPoly_mul (ρ z - ρ x) (ρ y - ρ z) (κ x z) (g z)
        (hκ.2.1 x z hz.2.2.1) (hdeg_g z hxz hzy)]
      rw [hg_bar z hxz hzy]
      unfold barInv
      rw [Finset.mul_sum]
    rw [hstep1]
    set S := (Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y)).erase x
    have hswap : ∑ z ∈ S, ∑ w ∈ Finset.univ.filter (fun w => z ≤ w ∧ w ≤ y),
          barInv ρ κ x z * (κ z w * g w) =
        ∑ w ∈ S, (∑ z ∈ (Finset.univ.filter (fun z => x ≤ z ∧ z ≤ w)).erase x,
          barInv ρ κ x z * κ z w) * g w := by
      have h1 : ∑ z ∈ S, ∑ w ∈ Finset.univ.filter (fun w => z ≤ w ∧ w ≤ y),
          barInv ρ κ x z * (κ z w * g w) =
          ∑ z ∈ S, ∑ w ∈ S, if z ≤ w then barInv ρ κ x z * (κ z w * g w) else 0 := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext w
        simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        rw [Finset.mem_erase, Finset.mem_filter] at hz
        constructor
        · rintro ⟨hzw, hwy⟩
          refine ⟨⟨?_, le_trans hz.2.2.1 hzw, hwy⟩, hzw⟩
          intro hwx
          exact hz.1 (le_antisymm (hwx ▸ hzw) hz.2.2.1)
        · rintro ⟨⟨_, _, hwy⟩, hzw⟩
          exact ⟨hzw, hwy⟩
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.sum_mul, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun z _ => (mul_assoc _ _ _).symm)
      ext z
      simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      rw [Finset.mem_erase, Finset.mem_filter] at hw
      constructor
      · rintro ⟨⟨hne, hxz, _⟩, hzw⟩
        exact ⟨hne, hxz, hzw⟩
      · rintro ⟨hne, hxz, hzw⟩
        exact ⟨⟨hne, hxz, le_trans hzw hw.2.2.2⟩, hzw⟩
    rw [hswap, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    rw [Finset.mem_erase, Finset.mem_filter] at hw
    have hxw : x ≤ w := hw.2.2.1
    have hne : x ≠ w := Ne.symm hw.1
    have hinv := barInv_kernel_conv_kernel hρ hκ x w hxw
    unfold incConv incDelta at hinv
    rw [if_neg hne] at hinv
    have hmemx : x ∈ Finset.univ.filter (fun z => x ≤ z ∧ z ≤ w) := by simp [hxw]
    rw [← Finset.add_sum_erase _ _ hmemx] at hinv
    have hbx : barInv ρ κ x x = 1 := by
      unfold barInv
      rw [Nat.sub_self, hκ.1 x]
      exact revPoly_one 0
    rw [hbx, one_mul] at hinv
    have hsum_eq : ∑ z ∈ (Finset.univ.filter (fun z => x ≤ z ∧ z ≤ w)).erase x,
        barInv ρ κ x z * κ z w = -(κ x w) := eq_neg_of_add_eq_zero_right hinv
    rw [hsum_eq, neg_mul]

end OMA.P_mo_373083

theorem OMA.solution : OMA.R_mo_373083_R1.H1 :=
  OMA.P_mo_373083.h1_proved
