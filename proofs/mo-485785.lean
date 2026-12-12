import OMAStatements.S_mo_485785
import Mathlib

/-!
# Proof of Sudakov's minoration (`mo-485785`)

We prove Sudakov's minoration via:
1. Reduction of any centered Gaussian vector `X : Ω → (Fin n → ℝ)` to `A *ᵥ Z` for i.i.d.
   standard normal `Z` using `ProbabilityTheory.multivariateGaussian` and `IsGaussian.ext`.
2. 1D Gaussian integration by parts (Stein's lemma) on `gaussianReal 0 1`.
3. Smooth-max (LogSumExp) Gaussian interpolation `U(θ) = cos θ • A Z + sin θ • (a / √2) W`
   yielding the Sudakov–Fernique comparison `E[max X_i] ≥ (a / √2) E[max W_i]`.
4. Elementary lower bound `E[max_{i < n} W_i] ≥ (1 / 76) √(log n)` via `M - W_0 ≥ 0`
   and Markov's inequality on `{W_0 ≤ 0} × {∃ i ≠ 0, W_i ≥ t}`.
-/

namespace OMA.P_mo_485785

open MeasureTheory ProbabilityTheory Real Filter Matrix
open scoped Topology BigOperators ENNReal NNReal RealInnerProductSpace MatrixOrder

/-- Standard Gaussian product measure on `Fin n → ℝ`. -/
noncomputable def stdPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

instance isProbabilityMeasure_stdPi (n : ℕ) : IsProbabilityMeasure (stdPi n) := by
  unfold stdPi; infer_instance

/-- Coordinatewise maximum on `Fin n → ℝ` for `0 < n`. -/
def vecMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x

private lemma le_vecMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    x i ≤ vecMax hn x :=
  Finset.le_sup' x (Finset.mem_univ i)

private lemma vecMax_le_iff {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {b : ℝ} :
    vecMax hn x ≤ b ↔ ∀ i : Fin n, x i ≤ b := by
  unfold vecMax
  exact ⟨fun h i => (Finset.le_sup' x (Finset.mem_univ i)).trans h,
    fun h => Finset.sup'_le _ _ (fun i _ => h i)⟩

private lemma continuous_mulVec_coord {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Continuous (fun z : Fin n → ℝ => (M *ᵥ z) i) := by
  have heq : (fun z : Fin n → ℝ => (M *ᵥ z) i) = fun z => ∑ k : Fin n, M i k * z k := by
    ext z; rfl
  rw [heq]
  exact continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (continuous_apply k)

private lemma continuous_vecMax {n : ℕ} (hn : 0 < n) : Continuous (vecMax hn) := by
  unfold vecMax
  have hgen : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      Continuous (fun x : Fin n → ℝ => s.sup' hs x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | insert a t hat ih =>
      intro hs
      by_cases ht : t.Nonempty
      · have heq : (fun x : Fin n → ℝ => (insert a t).sup' hs x) =
            fun x => max (x a) (t.sup' ht x) := by
          ext x; exact Finset.sup'_insert ht x
        rw [heq]
        exact (continuous_apply a).max (ih ht)
      · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        have heq : (fun x : Fin n → ℝ => (insert a t).sup' hs x) = fun x => x a := by
          ext x; subst hte; simp
        rw [heq]
        exact continuous_apply a
  exact hgen Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma vecMax_const_mul {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) (w : Fin n → ℝ) :
    vecMax hn (fun i => c * w i) = c * vecMax hn w := by
  apply le_antisymm
  · exact (vecMax_le_iff hn).mpr fun i => mul_le_mul_of_nonneg_left (le_vecMax hn w i) hc
  · rcases eq_or_lt_of_le hc with rfl | hcp
    · simp only [zero_mul]
      have h0 := le_vecMax hn (fun _ : Fin n => (0 : ℝ)) ⟨0, hn⟩
      exact h0
    · rw [← le_div_iff₀' hcp]
      exact (vecMax_le_iff hn).mpr fun i => by
        rw [le_div_iff₀' hcp]
        exact le_vecMax hn (fun j => c * w j) i

private lemma integrable_coord_stdPi {n : ℕ} (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => w i) (stdPi n) := by
  have hmp : MeasurePreserving (Function.eval i) (stdPi n) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.integrable_id
  rw [← hmp.map_eq] at hid
  exact (integrable_map_measure measurable_id.aestronglyMeasurable hmp.measurable.aemeasurable).mp hid

private lemma integral_coord_stdPi {n : ℕ} (i : Fin n) :
    ∫ w : Fin n → ℝ, w i ∂(stdPi n) = 0 := by
  have hmp : MeasurePreserving (Function.eval i) (stdPi n) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have h : ∫ w : Fin n → ℝ, id (Function.eval i w) ∂(stdPi n) =
      ∫ x : ℝ, id x ∂((stdPi n).map (Function.eval i)) :=
    (integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [hmp.map_eq] at h
  simpa using h

private lemma integrable_abs_coord_stdPi {n : ℕ} (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => |w i|) (stdPi n) :=
  (integrable_coord_stdPi i).abs

private lemma integrable_vecMax_stdPi {n : ℕ} (hn : 0 < n) :
    Integrable (vecMax hn) (stdPi n) := by
  refine Integrable.mono'
    (integrable_finsetSum Finset.univ (fun i _ => integrable_abs_coord_stdPi (n := n) i))
    (continuous_vecMax hn).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have h0 : w ⟨0, hn⟩ ≤ vecMax hn w := le_vecMax hn w ⟨0, hn⟩
    have h1 : |w ⟨0, hn⟩| ≤ ∑ i : Fin n, |w i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (w i)) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    linarith [neg_abs_le (w ⟨0, hn⟩)]
  · exact (vecMax_le_iff hn).mpr fun i =>
      (le_abs_self (w i)).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i))

/-! ### Part 2: 1D Gaussian integration by parts (Stein's lemma) -/

private lemma exp_neg_sq_div_two_mul_le (x : ℝ) :
    |x| * Real.exp (-x ^ 2 / 2) ≤ 2 * Real.exp (-x ^ 2 / 4) := by
  have h1 : x ^ 2 / 4 + 1 ≤ Real.exp (x ^ 2 / 4) := by linarith [Real.add_one_le_exp (x ^ 2 / 4)]
  have h2 : |x| ≤ x ^ 2 / 2 + 1 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  have h3 : |x| ≤ 2 * Real.exp (x ^ 2 / 4) := by linarith
  have hexp : Real.exp (-x ^ 2 / 2) = Real.exp (-x ^ 2 / 4) * (Real.exp (x ^ 2 / 4))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [hexp]
  have hpos : 0 < Real.exp (x ^ 2 / 4) := Real.exp_pos _
  have hmul : |x| * (Real.exp (x ^ 2 / 4))⁻¹ ≤ 2 := by
    rw [mul_inv_le_iff₀ hpos]; linarith
  calc |x| * (Real.exp (-x ^ 2 / 4) * (Real.exp (x ^ 2 / 4))⁻¹)
      = (|x| * (Real.exp (x ^ 2 / 4))⁻¹) * Real.exp (-x ^ 2 / 4) := by ring
    _ ≤ 2 * Real.exp (-x ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le

private lemma exp_neg_sq_div_two_mul_sq_le (x : ℝ) :
    x ^ 2 * Real.exp (-x ^ 2 / 2) ≤ 4 * Real.exp (-x ^ 2 / 4) := by
  have h1 : x ^ 2 / 4 ≤ Real.exp (x ^ 2 / 4) := by linarith [Real.add_one_le_exp (x ^ 2 / 4)]
  have hexp : Real.exp (-x ^ 2 / 2) = Real.exp (-x ^ 2 / 4) * (Real.exp (x ^ 2 / 4))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [hexp]
  have hpos : 0 < Real.exp (x ^ 2 / 4) := Real.exp_pos _
  have hmul : x ^ 2 * (Real.exp (x ^ 2 / 4))⁻¹ ≤ 4 := by
    rw [mul_inv_le_iff₀ hpos]; linarith
  calc x ^ 2 * (Real.exp (-x ^ 2 / 4) * (Real.exp (x ^ 2 / 4))⁻¹)
      = (x ^ 2 * (Real.exp (x ^ 2 / 4))⁻¹) * Real.exp (-x ^ 2 / 4) := by ring
    _ ≤ 4 * Real.exp (-x ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le

private lemma integrable_exp_neg_quarter_sq :
    Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 4)) := by
  have h : (fun x : ℝ => Real.exp (-x ^ 2 / 4)) = fun x => Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    ext x; congr 1; ring
  rw [h]
  exact integrable_exp_neg_mul_sq (by norm_num)

private lemma hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hdef : gaussianPDFReal 0 1 = fun y => (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := by
    ext y; simp [gaussianPDFReal]
  rw [hdef]
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    have h0 := ((hasDerivAt_pow 2 x).neg).div_const (2 : ℝ)
    have hval : -((2 : ℕ) * x ^ (2 - 1)) / 2 = -x := by norm_num; ring
    rwa [hval] at h0
  have h2 := (h1.exp).const_mul (√(2 * π))⁻¹
  have hval2 : (√(2 * π))⁻¹ * (Real.exp (-x ^ 2 / 2) * -x) =
      -x * ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) := by ring
  rwa [hval2] at h2

private lemma abs_sub_le_mul_of_deriv_le {g g' : ℝ → ℝ} {M : ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hM : ∀ x, |g' x| ≤ M) (x : ℝ) :
    |g x| ≤ |g 0| + M * |x| := by
  have hlip : ‖g x - g 0‖ ≤ M * ‖x - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hg y).hasDerivWithinAt) (fun y _ => by simpa [Real.norm_eq_abs] using hM y)
      convex_univ (Set.mem_univ 0) (Set.mem_univ x)
  simp only [Real.norm_eq_abs, sub_zero] at hlip
  calc |g x| = |(g x - g 0) + g 0| := by ring_nf
    _ ≤ |g x - g 0| + |g 0| := abs_add_le _ _
    _ ≤ M * |x| + |g 0| := by linarith
    _ = |g 0| + M * |x| := by ring

/-- 1D Stein's lemma for `C¹` functions with bounded derivative. -/
theorem stein_1d {g g' : ℝ → ℝ} {M : ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg'_meas : AEStronglyMeasurable g' volume)
    (hM : ∀ x, |g' x| ≤ M) :
    ∫ x, x * g x ∂(gaussianReal 0 1) = ∫ x, g' x ∂(gaussianReal 0 1) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  set φ := gaussianPDFReal 0 1
  have hφ_eq : ∀ x, φ x = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := fun x => by
    simp [φ, gaussianPDFReal]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hc0 : 0 ≤ (√(2 * π))⁻¹ := by positivity
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hF_deriv : ∀ x, HasDerivAt (fun y => g y * φ y) (g' x * φ x - x * g x * φ x) x := by
    intro x
    have hmul := (hg x).mul (hasDerivAt_gaussianPDFReal_zero_one x)
    have hval : g' x * φ x + g x * (-x * φ x) = g' x * φ x - x * g x * φ x := by ring
    rwa [hval] at hmul
  have hF_int : Integrable (fun x => g x * φ x) := by
    refine Integrable.mono'
      (integrable_exp_neg_quarter_sq.const_mul ((√(2 * π))⁻¹ * (|g 0| + 2 * M)))
      (hg_cont.aestronglyMeasurable.mul (stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable) ?_
    filter_upwards with x
    have hφnn : 0 ≤ φ x := gaussianPDFReal_nonneg 0 1 x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφnn, hφ_eq x]
    have hgx := abs_sub_le_mul_of_deriv_le hg hM x
    have hex1 : Real.exp (-x ^ 2 / 2) ≤ Real.exp (-x ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have hex2 := exp_neg_sq_div_two_mul_le x
    calc |g x| * ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2))
        ≤ (|g 0| + M * |x|) * ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hgx (by positivity)
      _ = (√(2 * π))⁻¹ * (|g 0| * Real.exp (-x ^ 2 / 2) + M * (|x| * Real.exp (-x ^ 2 / 2))) := by ring
      _ ≤ (√(2 * π))⁻¹ * (|g 0| * Real.exp (-x ^ 2 / 4) + M * (2 * Real.exp (-x ^ 2 / 4))) := by
          apply mul_le_mul_of_nonneg_left _ hc0
          exact add_le_add (mul_le_mul_of_nonneg_left hex1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hex2 hM0)
      _ = (√(2 * π))⁻¹ * (|g 0| + 2 * M) * Real.exp (-x ^ 2 / 4) := by ring
  have hg'_int : Integrable (fun x => g' x * φ x) := by
    refine Integrable.mono' ((integrable_gaussianPDFReal 0 1).const_mul M)
      (hg'_meas.mul (stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    exact mul_le_mul_of_nonneg_right (hM x) (gaussianPDFReal_nonneg 0 1 x)
  have hxg_int : Integrable (fun x => x * g x * φ x) := by
    refine Integrable.mono'
      (integrable_exp_neg_quarter_sq.const_mul ((√(2 * π))⁻¹ * (2 * |g 0| + 4 * M)))
      (((continuous_id.mul hg_cont).aestronglyMeasurable).mul
        (stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable) ?_
    filter_upwards with x
    have hφnn : 0 ≤ φ x := gaussianPDFReal_nonneg 0 1 x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hφnn, hφ_eq x]
    have hgx := abs_sub_le_mul_of_deriv_le hg hM x
    have hex2 := exp_neg_sq_div_two_mul_le x
    have hex3 := exp_neg_sq_div_two_mul_sq_le x
    have hxx : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
    calc |x| * |g x| * ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2))
        ≤ |x| * (|g 0| + M * |x|) * ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hgx (abs_nonneg _)
      _ = (√(2 * π))⁻¹ * (|g 0| * (|x| * Real.exp (-x ^ 2 / 2)) +
            M * ((|x| * |x|) * Real.exp (-x ^ 2 / 2))) := by ring
      _ = (√(2 * π))⁻¹ * (|g 0| * (|x| * Real.exp (-x ^ 2 / 2)) +
            M * (x ^ 2 * Real.exp (-x ^ 2 / 2))) := by rw [hxx]
      _ ≤ (√(2 * π))⁻¹ * (|g 0| * (2 * Real.exp (-x ^ 2 / 4)) +
            M * (4 * Real.exp (-x ^ 2 / 4))) := by
          apply mul_le_mul_of_nonneg_left _ hc0
          exact add_le_add (mul_le_mul_of_nonneg_left hex2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hex3 hM0)
      _ = (√(2 * π))⁻¹ * (2 * |g 0| + 4 * M) * Real.exp (-x ^ 2 / 4) := by ring
  have hzero : ∫ x, (g' x * φ x - x * g x * φ x) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hF_deriv (hg'_int.sub hxg_int) hF_int
  rw [integral_sub hg'_int hxg_int] at hzero
  have heq : ∫ x, x * g x * φ x = ∫ x, g' x * φ x := by linarith
  calc ∫ x, φ x * (x * g x) = ∫ x, x * g x * φ x := by congr 1; ext x; ring
    _ = ∫ x, g' x * φ x := heq
    _ = ∫ x, φ x * g' x := by congr 1; ext x; ring

/-! ### Part 4: Elementary lower bound on `E[max_{i < n} W_i]` for i.i.d. `N(0, 1)` -/

private lemma gaussianReal_Iic_zero :
    (gaussianReal 0 1 (Set.Iic 0)).toReal = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) one_ne_zero
  have hsym : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    have := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1 : ℝ)
    simpa using this
  have hge : gaussianReal 0 1 (Set.Ici 0) = gaussianReal 0 1 (Set.Iic 0) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext x; simp
    calc gaussianReal 0 1 (Set.Ici 0)
        = gaussianReal 0 1 ((fun x : ℝ => -x) ⁻¹' Set.Iic 0) := by rw [hpre]
      _ = ((gaussianReal 0 1).map (fun x : ℝ => -x)) (Set.Iic 0) := by
          rw [Measure.map_apply measurable_neg measurableSet_Iic]
      _ = gaussianReal 0 1 (Set.Iic 0) := by rw [hsym]
  have hioi : gaussianReal 0 1 (Set.Ioi 0) = gaussianReal 0 1 (Set.Ici 0) := by
    have h0 : gaussianReal 0 1 {0} = 0 := measure_singleton 0
    have hunion : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    rw [hunion, measure_union (by simp) measurableSet_Ioi, h0, zero_add]
  have hcompl : gaussianReal 0 1 (Set.Iic 0) + gaussianReal 0 1 (Set.Ioi 0) = 1 := by
    rw [← Set.compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
  rw [hioi, hge] at hcompl
  have hfin : gaussianReal 0 1 (Set.Iic 0) ≠ ⊤ := measure_ne_top _ _
  have hreal : (gaussianReal 0 1 (Set.Iic 0)).toReal + (gaussianReal 0 1 (Set.Iic 0)).toReal = 1 := by
    rw [← ENNReal.toReal_add hfin hfin, hcompl]; simp
  linarith

private lemma gaussianReal_Ici_lower (t : ℝ) (ht : 0 ≤ t) :
    (1 / 9 : ℝ) * Real.exp (-t ^ 2) ≤ (gaussianReal 0 1 (Set.Ici t)).toReal := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hsub : Set.Icc t (t + 1) ⊆ Set.Ici t := fun x hx => hx.1
  have hle_r : (gaussianReal 0 1 (Set.Icc t (t + 1))).toReal ≤
      (gaussianReal 0 1 (Set.Ici t)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  rw [gaussianReal_apply_eq_integral 0 hv (Set.Icc t (t + 1)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc (fun x _ => gaussianPDFReal_nonneg 0 1 x))] at hle_r
  have hpt : ∀ x ∈ Set.Icc t (t + 1),
      (1 / 9 : ℝ) * Real.exp (-t ^ 2) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hsq : x ^ 2 / 2 ≤ t ^ 2 + 1 := by
      have hx1 : x ≤ t + 1 := hx.2
      have hx0 : 0 ≤ x := le_trans ht hx.1
      nlinarith [sq_nonneg (t - 1)]
    have hexp : Real.exp (-(t ^ 2 + 1)) ≤ Real.exp (-x ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr; linarith
    have hpi : √(2 * π) ≤ 3 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    have hpi_inv : (1 / 3 : ℝ) ≤ (√(2 * π))⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
      exact hpi
    have he_lt : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he_inv : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
      exact he_lt
    calc (1 / 9 : ℝ) * Real.exp (-t ^ 2)
        = (1 / 3) * ((1 / 3) * Real.exp (-t ^ 2)) := by ring
      _ ≤ (√(2 * π))⁻¹ * (Real.exp (-1) * Real.exp (-t ^ 2)) :=
          mul_le_mul hpi_inv (mul_le_mul_of_nonneg_right he_inv (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = (√(2 * π))⁻¹ * Real.exp (-(t ^ 2 + 1)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hint_const : IntegrableOn (fun _ : ℝ => (1 / 9 : ℝ) * Real.exp (-t ^ 2)) (Set.Icc t (t + 1)) volume :=
    integrableOn_const (by simp)
  have hint_pdf : IntegrableOn (gaussianPDFReal 0 1) (Set.Icc t (t + 1)) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hmono := setIntegral_mono_on hint_const hint_pdf measurableSet_Icc hpt
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hmono
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hmono
  exact hmono.trans hle_r

/-- Elementary lower bound on the expected maximum of `n` i.i.d. standard Gaussians. -/
theorem stdPi_max_lower {n : ℕ} (hn : 0 < n) :
    (1 / 76 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ ∫ w, vecMax hn w ∂(stdPi n) := by
  by_cases h1 : n = 1
  · subst h1
    simp only [Nat.cast_one, Real.log_one, Real.sqrt_zero, mul_zero]
    have heq : (fun w : Fin 1 → ℝ => vecMax hn w) = fun w => w 0 := by
      ext w; unfold vecMax; simp
    rw [heq, integral_coord_stdPi (0 : Fin 1)]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    have hm : 1 ≤ m := by omega
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlog_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by norm_cast)
    set t : ℝ := (1 / 2 : ℝ) * Real.sqrt (Real.log ((m + 1 : ℕ) : ℝ))
    have ht : 0 ≤ t := by positivity
    set E : Set (Fin (m + 1) → ℝ) := {w | w 0 ≤ 0 ∧ ∃ j : Fin m, t ≤ w j.succ}
    set B : Set (Fin m → ℝ) := {y | ∃ j : Fin m, t ≤ y j}
    have hB_compl : Bᶜ = Set.univ.pi (fun _ : Fin m => Set.Iio t) := by
      ext y; simp [B]
    have hB_meas : MeasurableSet B := by
      rw [← MeasurableSet.compl_iff, hB_compl]
      exact MeasurableSet.univ_pi (fun _ => measurableSet_Iio)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
    have hE_eq : E = e ⁻¹' (Set.Iic (0 : ℝ) ×ˢ B) := by
      ext w
      rfl
    have hE_meas : MeasurableSet E := by
      rw [hE_eq]
      exact (measurableSet_Iic.prod hB_meas).preimage e.measurable
    have hmp : MeasurePreserving e (stdPi (m + 1)) ((gaussianReal 0 1).prod (stdPi m)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) 0
    have hE_prob : stdPi (m + 1) E = gaussianReal 0 1 (Set.Iic 0) * stdPi m B := by
      rw [hE_eq, hmp.measure_preimage (measurableSet_Iic.prod hB_meas).nullMeasurableSet,
        Measure.prod_prod]
    have hBc_prob : stdPi m Bᶜ = (gaussianReal 0 1 (Set.Iio t)) ^ m := by
      rw [hB_compl, stdPi, Measure.pi_pi]
      simp
    have hB_prob_add : stdPi m B + stdPi m Bᶜ = 1 := by
      rw [measure_add_measure_compl hB_meas, measure_univ]
    set p : ℝ := (gaussianReal 0 1 (Set.Ici t)).toReal
    have hp_compl : (gaussianReal 0 1 (Set.Iio t)).toReal = 1 - p := by
      have hadd : gaussianReal 0 1 (Set.Iio t) + gaussianReal 0 1 (Set.Ici t) = 1 := by
        rw [← Set.compl_Iio, measure_add_measure_compl measurableSet_Iio, measure_univ]
      have hreal : (gaussianReal 0 1 (Set.Iio t)).toReal + p = 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hadd]; simp
      linarith
    have hB_real : (stdPi m B).toReal = 1 - (1 - p) ^ m := by
      have hreal : (stdPi m B).toReal + (stdPi m Bᶜ).toReal = 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hB_prob_add]; simp
      rw [hBc_prob, ENNReal.toReal_pow, hp_compl] at hreal
      linarith
    have hE_real : (stdPi (m + 1) E).toReal = (1 / 2) * (1 - (1 - p) ^ m) := by
      rw [hE_prob, ENNReal.toReal_mul, gaussianReal_Iic_zero, hB_real]
    have hp_low : (1 / 9 : ℝ) * Real.exp (-t ^ 2) ≤ p := gaussianReal_Ici_lower t ht
    have hmp_low : (1 / 18 : ℝ) ≤ (m : ℝ) * p := by
      have ht2 : 4 * t ^ 2 = Real.log ((m + 1 : ℕ) : ℝ) := by
        dsimp [t]; rw [mul_pow, Real.sq_sqrt hlog_nn]; ring
      have hexp4 : (Real.exp (-t ^ 2)) ^ 4 = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [← Real.exp_nat_mul]
        have harg : (4 : ℕ) * (-t ^ 2) = -Real.log ((m + 1 : ℕ) : ℝ) := by
          have : ((4 : ℕ) : ℝ) = 4 := by norm_num
          rw [this]; linarith
        rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
      have hpow4 : ((1 / 2 : ℝ)) ^ 4 ≤ ((m : ℝ) * Real.exp (-t ^ 2)) ^ 4 := by
        rw [mul_pow, hexp4]
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [le_mul_inv_iff₀ hpos]
        push_cast
        have hm4 : (m : ℝ) ≤ (m : ℝ) ^ 4 := by
          have : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hmR
          nlinarith
        nlinarith
      have hhalf : (1 / 2 : ℝ) ≤ (m : ℝ) * Real.exp (-t ^ 2) := by
        by_contra hlt
        push Not at hlt
        have hlt4 : ((m : ℝ) * Real.exp (-t ^ 2)) ^ 4 < ((1 / 2 : ℝ)) ^ 4 :=
          pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
        linarith
      calc (1 / 18 : ℝ) = (1 / 9) * (1 / 2) := by norm_num
        _ ≤ (1 / 9) * ((m : ℝ) * Real.exp (-t ^ 2)) := by linarith
        _ = (m : ℝ) * ((1 / 9) * Real.exp (-t ^ 2)) := by ring
        _ ≤ (m : ℝ) * p := mul_le_mul_of_nonneg_left hp_low (by positivity)
    have h1mp_nn : 0 ≤ 1 - p := by
      rw [← hp_compl]; exact ENNReal.toReal_nonneg
    have hpow_le : (1 - p) ^ m ≤ 18 / 19 := by
      have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
      have h2 : (1 - p) ^ m ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ h1mp_nn h1 m
      rw [← Real.exp_nat_mul] at h2
      have h3 : Real.exp ((m : ℕ) * (-p)) ≤ Real.exp (-(1 / 18 : ℝ)) := by
        apply Real.exp_le_exp.mpr; linarith
      have h4 : Real.exp (-(1 / 18 : ℝ)) ≤ 18 / 19 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.add_one_le_exp (1 / 18 : ℝ)
        linarith
      exact h2.trans (h3.trans h4)
    have hE_ge : (1 / 38 : ℝ) ≤ (stdPi (m + 1) E).toReal := by
      rw [hE_real]; linarith
    have hint_diff : Integrable (fun w : Fin (m + 1) → ℝ => vecMax hn w - w 0) (stdPi (m + 1)) :=
      (integrable_vecMax_stdPi hn).sub (integrable_coord_stdPi 0)
    have hnn : ∀ w : Fin (m + 1) → ℝ, 0 ≤ vecMax hn w - w 0 := fun w =>
      sub_nonneg.mpr (le_vecMax hn w (0 : Fin (m + 1)))
    have honE : ∀ w ∈ E, t ≤ vecMax hn w - w 0 := by
      rintro w ⟨hw0, j, hj⟩
      have hle : w j.succ ≤ vecMax hn w := le_vecMax hn w j.succ
      linarith
    have hstep1 : t * (stdPi (m + 1) E).toReal ≤
        ∫ w in E, (vecMax hn w - w 0) ∂(stdPi (m + 1)) := by
      have hmono := setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
        hint_diff.integrableOn hE_meas honE
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] at hmono
      exact hmono
    have hstep2 : ∫ w in E, (vecMax hn w - w 0) ∂(stdPi (m + 1)) ≤
        ∫ w, (vecMax hn w - w 0) ∂(stdPi (m + 1)) :=
      setIntegral_le_integral hint_diff (ae_of_all _ hnn)
    have hstep3 : ∫ w, (vecMax hn w - w 0) ∂(stdPi (m + 1)) =
        ∫ w, vecMax hn w ∂(stdPi (m + 1)) := by
      rw [integral_sub (integrable_vecMax_stdPi hn) (integrable_coord_stdPi 0),
        integral_coord_stdPi 0, sub_zero]
    have hfinal : (1 / 76 : ℝ) * Real.sqrt (Real.log ((m + 1 : ℕ) : ℝ)) ≤
        t * (stdPi (m + 1) E).toReal := by
      calc (1 / 76 : ℝ) * Real.sqrt (Real.log ((m + 1 : ℕ) : ℝ))
          = t * (1 / 38) := by dsimp [t]; ring
        _ ≤ t * (stdPi (m + 1) E).toReal := mul_le_mul_of_nonneg_left hE_ge ht
    exact hfinal.trans (hstep1.trans (hstep2.trans hstep3.le))

/-! ### Part 3: Smooth-max (LogSumExp) Gaussian interpolation (Sudakov–Fernique) -/

/-- LogSumExp smooth approximation to `vecMax`. -/
noncomputable def lse {n : ℕ} (β : ℝ) (u : Fin n → ℝ) : ℝ :=
  (1 / β) * Real.log (∑ i : Fin n, Real.exp (β * u i))

/-- Softmax weights `p_i(u) = exp(β u_i) / ∑_j exp(β u_j)`. -/
noncomputable def wt {n : ℕ} (β : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (β * u i) / ∑ j : Fin n, Real.exp (β * u j)

private lemma sum_exp_pos {n : ℕ} (hn : 0 < n) (β : ℝ) (u : Fin n → ℝ) :
    0 < ∑ j : Fin n, Real.exp (β * u j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma wt_pos {n : ℕ} (hn : 0 < n) (β : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    0 < wt β u i :=
  div_pos (Real.exp_pos _) (sum_exp_pos hn β u)

private lemma wt_le_one {n : ℕ} (hn : 0 < n) (β : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    wt β u i ≤ 1 := by
  unfold wt
  rw [div_le_one (sum_exp_pos hn β u)]
  exact Finset.single_le_sum (f := fun j => Real.exp (β * u j))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)

private lemma sum_wt_eq_one {n : ℕ} (hn : 0 < n) (β : ℝ) (u : Fin n → ℝ) :
    ∑ i : Fin n, wt β u i = 1 := by
  unfold wt
  rw [← Finset.sum_div, div_self (sum_exp_pos hn β u).ne']

private lemma vecMax_le_lse {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (u : Fin n → ℝ) :
    vecMax hn u ≤ lse β u := by
  refine (vecMax_le_iff hn).mpr fun i => ?_
  unfold lse
  have h1 : Real.exp (β * u i) ≤ ∑ j : Fin n, Real.exp (β * u j) :=
    Finset.single_le_sum (f := fun j => Real.exp (β * u j))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have h2 : β * u i ≤ Real.log (∑ j : Fin n, Real.exp (β * u j)) := by
    rw [← Real.log_exp (β * u i)]
    exact Real.log_le_log (Real.exp_pos _) h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hβ]
  linarith

private lemma lse_le_vecMax_add {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (u : Fin n → ℝ) :
    lse β u ≤ vecMax hn u + Real.log (n : ℝ) / β := by
  unfold lse
  have h1 : ∑ j : Fin n, Real.exp (β * u j) ≤ (n : ℝ) * Real.exp (β * vecMax hn u) := by
    calc ∑ j : Fin n, Real.exp (β * u j)
        ≤ ∑ _j : Fin n, Real.exp (β * vecMax hn u) :=
          Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (le_vecMax hn u j) hβ.le)
      _ = (n : ℝ) * Real.exp (β * vecMax hn u) := by simp
  have h2 : Real.log (∑ j : Fin n, Real.exp (β * u j)) ≤
      Real.log (n : ℝ) + β * vecMax hn u := by
    have hlog := Real.log_le_log (sum_exp_pos hn β u) h1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    exact hlog
  rw [one_div, inv_mul_eq_div]
  have hdiv : Real.log (∑ j : Fin n, Real.exp (β * u j)) / β ≤
      (Real.log (n : ℝ) + β * vecMax hn u) / β :=
    div_le_div_of_nonneg_right h2 hβ.le
  calc Real.log (∑ j : Fin n, Real.exp (β * u j)) / β
      ≤ (Real.log (n : ℝ) + β * vecMax hn u) / β := hdiv
    _ = vecMax hn u + Real.log (n : ℝ) / β := by field_simp; ring

private lemma hasDerivAt_lse_comp {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    {u : ℝ → Fin n → ℝ} {d : Fin n → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s => u s i) (d i) t) :
    HasDerivAt (fun s => lse β (u s)) (∑ i : Fin n, wt β (u t) i * d i) t := by
  unfold lse
  have hsum : HasDerivAt (fun s => ∑ i : Fin n, Real.exp (β * u s i))
      (∑ i : Fin n, Real.exp (β * u t i) * (β * d i)) t := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ((hu i).const_mul β).exp)
  have hlog := (hsum.log (sum_exp_pos hn β (u t)).ne').const_mul (1 / β)
  have hval : 1 / β * ((∑ i : Fin n, Real.exp (β * u t i) * (β * d i)) /
      ∑ i : Fin n, Real.exp (β * u t i)) = ∑ i : Fin n, wt β (u t) i * d i := by
    rw [one_div, inv_mul_eq_div, div_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wt
    have hne : β ≠ 0 := hβ.ne'
    have hZ : ∑ j : Fin n, Real.exp (β * u t j) ≠ 0 := (sum_exp_pos hn β (u t)).ne'
    field_simp
  rwa [hval] at hlog

private lemma hasDerivAt_wt_comp {n : ℕ} (hn : 0 < n) (β : ℝ)
    {u : ℝ → Fin n → ℝ} {d : Fin n → ℝ} {t : ℝ}
    (hu : ∀ j, HasDerivAt (fun s => u s j) (d j) t) (i : Fin n) :
    HasDerivAt (fun s => wt β (u s) i)
      (β * (wt β (u t) i * d i - wt β (u t) i * ∑ j : Fin n, wt β (u t) j * d j)) t := by
  unfold wt
  have hnum : HasDerivAt (fun s => Real.exp (β * u s i))
      (Real.exp (β * u t i) * (β * d i)) t := ((hu i).const_mul β).exp
  have hden : HasDerivAt (fun s => ∑ j : Fin n, Real.exp (β * u s j))
      (∑ j : Fin n, Real.exp (β * u t j) * (β * d j)) t := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => ((hu j).const_mul β).exp)
  have hdiv := hnum.div hden (sum_exp_pos hn β (u t)).ne'
  set Z := ∑ j : Fin n, Real.exp (β * u t j)
  have hZ : Z ≠ 0 := (sum_exp_pos hn β (u t)).ne'
  have hsum : ∑ j : Fin n, Real.exp (β * u t j) / Z * d j =
      (∑ j : Fin n, Real.exp (β * u t j) * d j) / Z := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
  have hsum2 : ∑ j : Fin n, Real.exp (β * u t j) * (β * d j) =
      β * ∑ j : Fin n, Real.exp (β * u t j) * d j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hval : (Real.exp (β * u t i) * (β * d i) * Z -
      Real.exp (β * u t i) * ∑ j : Fin n, Real.exp (β * u t j) * (β * d j)) / Z ^ 2 =
      β * (Real.exp (β * u t i) / Z * d i -
        Real.exp (β * u t i) / Z * ∑ j : Fin n, Real.exp (β * u t j) / Z * d j) := by
    rw [hsum, hsum2]; field_simp
  rwa [hval] at hdiv

/-- Pure finite-sum algebraic identity for the Gaussian interpolation derivative. -/
private lemma interpolation_algebra {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (hq : ∑ i : Fin n, q i = 1) (β sgn cs c a : ℝ) (hc : c ^ 2 = a ^ 2 / 2) :
    (∑ i : Fin n, ∑ k : Fin n, (-sgn * A i k) *
      (β * cs * (q i * A i k - q i * ∑ j : Fin n, q j * A j k))) +
    (∑ i : Fin n, (cs * c) * (β * (sgn * c) * (q i - q i * q i))) =
    (β * (sgn * cs) / 2) *
      ∑ i : Fin n, ∑ j : Fin n,
        ((if i = j then (0 : ℝ) else a ^ 2) - ∑ k : Fin n, (A i k - A j k) ^ 2) *
          (q i * q j) := by
  set S : Fin n → Fin n → ℝ := fun i j => ∑ k : Fin n, A i k * A j k
  have hpart1 :
      ∑ i : Fin n, ∑ k : Fin n, (-sgn * A i k) *
        (β * cs * (q i * A i k - q i * ∑ j : Fin n, q j * A j k)) =
      -(β * (sgn * cs)) * (∑ i : Fin n, q i * S i i - ∑ i : Fin n, ∑ j : Fin n, q i * q j * S i j) := by
    have hinner : ∀ i : Fin n,
        ∑ k : Fin n, (-sgn * A i k) *
          (β * cs * (q i * A i k - q i * ∑ j : Fin n, q j * A j k)) =
        -(β * (sgn * cs)) * (q i * S i i - ∑ j : Fin n, q i * q j * S i j) := by
      intro i
      have h1 : ∀ k : Fin n, (-sgn * A i k) *
          (β * cs * (q i * A i k - q i * ∑ j : Fin n, q j * A j k)) =
          -(β * (sgn * cs)) * (q i * (A i k * A i k) - ∑ j : Fin n, q i * q j * (A i k * A j k)) := by
        intro k
        have hsum_eq : ∑ j : Fin n, q i * q j * (A i k * A j k) =
            A i k * (q i * ∑ j : Fin n, q j * A j k) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_eq]; ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
    simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hpart2 :
      ∑ i : Fin n, (cs * c) * (β * (sgn * c) * (q i - q i * q i)) =
      (β * (sgn * cs) / 2) * (a ^ 2 * (1 - ∑ i : Fin n, q i * q i)) := by
    have h1 : ∀ i : Fin n, (cs * c) * (β * (sgn * c) * (q i - q i * q i)) =
        (β * (sgn * cs) / 2) * (a ^ 2 * (q i - q i * q i)) := by
      intro i
      calc (cs * c) * (β * (sgn * c) * (q i - q i * q i))
          = β * (sgn * cs) * c ^ 2 * (q i - q i * q i) := by ring
        _ = β * (sgn * cs) * (a ^ 2 / 2) * (q i - q i * q i) := by rw [hc]
        _ = (β * (sgn * cs) / 2) * (a ^ 2 * (q i - q i * q i)) := by ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, hq]
  have hdist :
      ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, (A i k - A j k) ^ 2) * (q i * q j) =
      2 * (∑ i : Fin n, q i * S i i - ∑ i : Fin n, ∑ j : Fin n, q i * q j * S i j) := by
    have hexp : ∀ i j : Fin n, (∑ k : Fin n, (A i k - A j k) ^ 2) * (q i * q j) =
        (S i i * q i) * q j + q i * (S j j * q j) - 2 * (q i * q j * S i j) := by
      intro i j
      have hk : ∑ k : Fin n, (A i k - A j k) ^ 2 = S i i + S j j - 2 * S i j := by
        have : ∀ k, (A i k - A j k) ^ 2 = A i k * A i k + A j k * A j k - 2 * (A i k * A j k) :=
          fun k => by ring
        simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      rw [hk]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hq, mul_one, one_mul]
    have hcomm : ∑ i : Fin n, S i i * q i = ∑ i : Fin n, q i * S i i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]; ring
  have ha2 :
      ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else a ^ 2) * (q i * q j) =
      a ^ 2 * (1 - ∑ i : Fin n, q i * q i) := by
    have h1 : ∀ i j : Fin n, (if i = j then (0 : ℝ) else a ^ 2) * (q i * q j) =
        a ^ 2 * (q i * q j) - (if i = j then a ^ 2 * (q i * q j) else 0) := by
      intro i j; by_cases hij : i = j <;> simp [hij]
    simp_rw [h1, Finset.sum_sub_distrib]
    have hdiag : ∑ i : Fin n, ∑ j : Fin n, (if i = j then a ^ 2 * (q i * q j) else 0) =
        a ^ 2 * ∑ i : Fin n, q i * q i := by
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
    have hprod : ∑ i : Fin n, ∑ j : Fin n, a ^ 2 * (q i * q j) = a ^ 2 := by
      simp_rw [← Finset.mul_sum, hq, mul_one, hq, mul_one]
    rw [hdiag, hprod]; ring
  rw [hpart1, hpart2]
  have hrhs : ∑ i : Fin n, ∑ j : Fin n,
      ((if i = j then (0 : ℝ) else a ^ 2) - ∑ k : Fin n, (A i k - A j k) ^ 2) * (q i * q j) =
      (∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else a ^ 2) * (q i * q j)) -
      (∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, (A i k - A j k) ^ 2) * (q i * q j)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hrhs, ha2, hdist]; ring

/-- Direct Stein's lemma on `stdPi n` for `z ↦ z k * wt β (v + M *ᵥ z) i`. -/
private lemma stein_stdPi_mulVec {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    ∫ z : Fin n → ℝ, z k * wt β (fun j => v j + (M *ᵥ z) j) i ∂(stdPi n) =
      ∫ z : Fin n → ℝ,
        β * (wt β (fun j => v j + (M *ᵥ z) j) i * M i k -
          wt β (fun j => v j + (M *ᵥ z) j) i *
            ∑ j : Fin n, wt β (fun l => v l + (M *ᵥ z) l) j * M j k) ∂(stdPi n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k
  have hmp : MeasurePreserving e (stdPi (m + 1)) ((gaussianReal 0 1).prod (stdPi m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) k
  have hmp_symm : MeasurePreserving e.symm ((gaussianReal 0 1).prod (stdPi m)) (stdPi (m + 1)) :=
    hmp.symm
  have hcont_wt : ∀ j, Continuous (fun z : Fin (m + 1) → ℝ =>
      wt β (fun l => v l + (M *ᵥ z) l) j) := by
    intro j
    unfold wt
    refine Continuous.div ?_ ?_ (fun z => (sum_exp_pos hn β _).ne')
    · exact Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (continuous_mulVec_coord M j)))
    · exact continuous_finsetSum Finset.univ fun r _ => Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (continuous_mulVec_coord M r)))
  have hmeas_lhs : Measurable (fun z : Fin (m + 1) → ℝ =>
      z k * wt β (fun j => v j + (M *ᵥ z) j) i) :=
    ((continuous_apply k).mul (hcont_wt i)).measurable
  have hmeas_rhs : Measurable (fun z : Fin (m + 1) → ℝ =>
      β * (wt β (fun j => v j + (M *ᵥ z) j) i * M i k -
        wt β (fun j => v j + (M *ᵥ z) j) i *
          ∑ j : Fin (m + 1), wt β (fun l => v l + (M *ᵥ z) l) j * M j k)) :=
    (continuous_const.mul
      (((hcont_wt i).mul continuous_const).sub
        ((hcont_wt i).mul (continuous_finsetSum Finset.univ fun j _ =>
          (hcont_wt j).mul continuous_const)))).measurable
  rw [← hmp_symm.integral_comp e.symm.measurableEmbedding,
      ← hmp_symm.integral_comp e.symm.measurableEmbedding]
  have hint_lhs : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      (e.symm p) k * wt β (fun j => v j + (M *ᵥ (e.symm p)) j) i)
      ((gaussianReal 0 1).prod (stdPi m)) := by
    refine Integrable.mono'
      ((IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs.comp_fst (ν := stdPi m))
      (hmeas_lhs.comp e.symm.measurable).aestronglyMeasurable ?_
    filter_upwards with p
    have hek : e.symm p k = p.1 := by simp [e]
    rw [hek, Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_pos hn β _ i).le]
    exact mul_le_of_le_one_right (abs_nonneg _) (wt_le_one hn β _ i)
  have hbd_rhs : ∃ C : ℝ, ∀ z : Fin (m + 1) → ℝ,
      |β * (wt β (fun j => v j + (M *ᵥ z) j) i * M i k -
        wt β (fun j => v j + (M *ᵥ z) j) i *
          ∑ j : Fin (m + 1), wt β (fun l => v l + (M *ᵥ z) l) j * M j k)| ≤ C := by
    refine ⟨β * (|M i k| + ∑ j : Fin (m + 1), |M j k|), fun z => ?_⟩
    rw [abs_mul, abs_of_nonneg hβ.le]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    calc |wt β _ i * M i k - wt β _ i * ∑ j, wt β _ j * M j k|
        ≤ |wt β _ i * M i k| + |wt β _ i * ∑ j, wt β _ j * M j k| := abs_sub _ _
      _ ≤ |M i k| + |∑ j, wt β _ j * M j k| := by
          apply add_le_add
          · rw [abs_mul, abs_of_nonneg (wt_pos hn β _ i).le]
            exact mul_le_of_le_one_left (abs_nonneg _) (wt_le_one hn β _ i)
          · rw [abs_mul, abs_of_nonneg (wt_pos hn β _ i).le]
            exact mul_le_of_le_one_left (abs_nonneg _) (wt_le_one hn β _ i)
      _ ≤ |M i k| + ∑ j, |M j k| := by
          refine add_le_add le_rfl ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_of_nonneg (wt_pos hn β _ j).le]
          exact mul_le_of_le_one_left (abs_nonneg _) (wt_le_one hn β _ j)
  obtain ⟨C, hC⟩ := hbd_rhs
  have hint_rhs : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      β * (wt β (fun j => v j + (M *ᵥ (e.symm p)) j) i * M i k -
        wt β (fun j => v j + (M *ᵥ (e.symm p)) j) i *
          ∑ j : Fin (m + 1), wt β (fun l => v l + (M *ᵥ (e.symm p)) l) j * M j k))
      ((gaussianReal 0 1).prod (stdPi m)) :=
    Integrable.mono' (integrable_const C) (hmeas_rhs.comp e.symm.measurable).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC (e.symm p))
  rw [integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_rhs]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hek : ∀ t : ℝ, e.symm (t, y) k = t := fun t => by simp [e]
  simp_rw [hek]
  have hderiv_coord : ∀ t : ℝ, ∀ j : Fin (m + 1),
      HasDerivAt (fun s => v j + (M *ᵥ e.symm (s, y)) j) (M j k) t := by
    intro t j
    have hmv : ∀ s : ℝ, (M *ᵥ e.symm (s, y)) j =
        M j k * s + ∑ l ∈ Finset.univ.erase k, M j l * e.symm (t, y) l := by
      intro s
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hek s]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have hne : l ≠ k := Finset.ne_of_mem_erase hl
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
      have heql : e.symm (s, y) (k.succAbove r) = y r := by simp [e]
      have heql2 : e.symm (t, y) (k.succAbove r) = y r := by simp [e]
      rw [heql, heql2]
    simp_rw [hmv]
    have h1 := ((hasDerivAt_id t).const_mul (M j k)).add_const
      (∑ l ∈ Finset.univ.erase k, M j l * e.symm (t, y) l)
    have h2 := h1.const_add (v j)
    simpa [mul_one] using h2
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt (fun s => wt β (fun j => v j + (M *ᵥ e.symm (s, y)) j) i)
        (β * (wt β (fun j => v j + (M *ᵥ e.symm (t, y)) j) i * M i k -
          wt β (fun j => v j + (M *ᵥ e.symm (t, y)) j) i *
            ∑ j : Fin (m + 1), wt β (fun l => v l + (M *ᵥ e.symm (t, y)) l) j * M j k)) t :=
    fun t => hasDerivAt_wt_comp hn β (u := fun s j => v j + (M *ᵥ e.symm (s, y)) j)
      (d := fun j => M j k) (hderiv_coord t) i
  refine stein_1d hg_deriv ?_ (fun t => hC (e.symm (t, y)))
  exact (hmeas_rhs.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable

/-- Sudakov–Fernique comparison on `stdPi n`: if `∑_k (A_{ik} - A_{jk})^2 ≥ a^2` for `i ≠ j`,
then `(a / √2) E[max W_i] ≤ E[max (A *ᵥ Z)_i]`. -/
theorem sudakov_fernique_stdPi {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    {a : ℝ} (ha : 0 < a)
    (hsep : ∀ i j : Fin n, i ≠ j → a ^ 2 ≤ ∑ k : Fin n, (A i k - A j k) ^ 2) :
    (a / Real.sqrt 2) * ∫ w, vecMax hn w ∂(stdPi n) ≤
      ∫ z, vecMax hn (A *ᵥ z) ∂(stdPi n) := by
  let μ := (stdPi n).prod (stdPi n)
  let c : ℝ := a / Real.sqrt 2
  have hc_sq : c ^ 2 = a ^ 2 / 2 := by
    dsimp [c]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hc_pos : 0 < c := by positivity
  let U : ℝ → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ :=
    fun θ p i => Real.cos θ * (A *ᵥ p.1) i + Real.sin θ * (c * p.2 i)
  let U' : ℝ → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ :=
    fun θ p i => -Real.sin θ * (A *ᵥ p.1) i + Real.cos θ * (c * p.2 i)
  have hint_Az : ∀ i, Integrable (fun z : Fin n → ℝ => (A *ᵥ z) i) (stdPi n) := fun i => by
    have heq : (fun z : Fin n → ℝ => (A *ᵥ z) i) = fun z => ∑ k : Fin n, A i k * z k := by
      ext z; rfl
    rw [heq]
    exact integrable_finsetSum Finset.univ fun k _ => (integrable_coord_stdPi k).const_mul (A i k)
  have hcont_Az : Continuous (fun z : Fin n → ℝ => A *ᵥ z) :=
    continuous_pi fun i => continuous_mulVec_coord A i
  have hint_max_Az : Integrable (fun z : Fin n → ℝ => vecMax hn (A *ᵥ z)) (stdPi n) := by
    refine Integrable.mono'
      (integrable_finsetSum Finset.univ (fun i _ => (hint_Az i).abs))
      ((continuous_vecMax hn).comp hcont_Az).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h0 : (A *ᵥ z) ⟨0, hn⟩ ≤ vecMax hn (A *ᵥ z) := le_vecMax hn (A *ᵥ z) ⟨0, hn⟩
      have h1 : |(A *ᵥ z) ⟨0, hn⟩| ≤ ∑ i : Fin n, |(A *ᵥ z) i| :=
        Finset.single_le_sum (f := fun i => |(A *ᵥ z) i|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      linarith [neg_abs_le ((A *ᵥ z) ⟨0, hn⟩)]
    · exact (vecMax_le_iff hn).mpr fun i =>
        (le_abs_self _).trans
          (Finset.single_le_sum (f := fun j => |(A *ᵥ z) j|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hbeta : ∀ β : ℝ, 0 < β →
      c * ∫ w, vecMax hn w ∂(stdPi n) ≤
        ∫ z, vecMax hn (A *ᵥ z) ∂(stdPi n) + Real.log (n : ℝ) / β := by
    intro β hβ
    let Φ : ℝ → ℝ := fun θ => ∫ p, lse β (U θ p) ∂μ
    let F' : ℝ → (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
      fun θ p => ∑ i : Fin n, wt β (U θ p) i * U' θ p i
    let bound : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
      fun p => ∑ i : Fin n, (|(A *ᵥ p.1) i| + c * |p.2 i|)
    have hbound_int : Integrable bound μ := by
      refine integrable_finsetSum Finset.univ fun i _ => ?_
      exact ((hint_Az i).abs.comp_fst (ν := stdPi n)).add
        (((integrable_abs_coord_stdPi i).const_mul c).comp_snd (μ := stdPi n))
    have hU_cont : ∀ θ, Continuous (fun p => U θ p) := fun θ =>
      continuous_pi fun i =>
        (continuous_const.mul ((continuous_mulVec_coord A i).comp continuous_fst)).add
        (continuous_const.mul (continuous_const.mul ((continuous_apply i).comp continuous_snd)))
    have hU'_cont : ∀ θ, Continuous (fun p => U' θ p) := fun θ =>
      continuous_pi fun i =>
        (continuous_const.mul ((continuous_mulVec_coord A i).comp continuous_fst)).add
        (continuous_const.mul (continuous_const.mul ((continuous_apply i).comp continuous_snd)))
    have hlse_cont : Continuous (fun u : Fin n → ℝ => lse β u) := by
      unfold lse
      exact continuous_const.mul (Continuous.log
        (continuous_finsetSum Finset.univ fun i _ =>
          Real.continuous_exp.comp (continuous_const.mul (continuous_apply i)))
        (fun u => (sum_exp_pos hn β u).ne'))
    have hwt_cont : ∀ i, Continuous (fun u : Fin n → ℝ => wt β u i) := fun i => by
      unfold wt
      exact Continuous.div
        (Real.continuous_exp.comp (continuous_const.mul (continuous_apply i)))
        (continuous_finsetSum Finset.univ fun j _ =>
          Real.continuous_exp.comp (continuous_const.mul (continuous_apply j)))
        (fun u => (sum_exp_pos hn β u).ne')
    have hlse_int : ∀ θ, Integrable (fun p => lse β (U θ p)) μ := by
      intro θ
      refine Integrable.mono'
        (hbound_int.add (integrable_const |Real.log (n : ℝ) / β|))
        (hlse_cont.comp (hU_cont θ)).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_le]
      have hlo := vecMax_le_lse hn hβ (U θ p)
      have hhi := lse_le_vecMax_add hn hβ (U θ p)
      have hU_le : ∀ i, |U θ p i| ≤ |(A *ᵥ p.1) i| + c * |p.2 i| := by
        intro i
        dsimp [U]
        calc |Real.cos θ * (A *ᵥ p.1) i + Real.sin θ * (c * p.2 i)|
            ≤ |Real.cos θ * (A *ᵥ p.1) i| + |Real.sin θ * (c * p.2 i)| := abs_add_le _ _
          _ = |Real.cos θ| * |(A *ᵥ p.1) i| + |Real.sin θ| * (c * |p.2 i|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos]
          _ ≤ 1 * |(A *ᵥ p.1) i| + 1 * (c * |p.2 i|) :=
              add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (by positivity))
          _ = |(A *ᵥ p.1) i| + c * |p.2 i| := by ring
      have hmax_le : |vecMax hn (U θ p)| ≤ bound p := by
        rw [abs_le]
        constructor
        · have h0 : U θ p ⟨0, hn⟩ ≤ vecMax hn (U θ p) := le_vecMax hn (U θ p) ⟨0, hn⟩
          have h1 : |U θ p ⟨0, hn⟩| ≤ bound p :=
            (hU_le ⟨0, hn⟩).trans (Finset.single_le_sum
              (f := fun i => |(A *ᵥ p.1) i| + c * |p.2 i|)
              (fun _ _ => by positivity) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
          linarith [neg_abs_le (U θ p ⟨0, hn⟩)]
        · exact (vecMax_le_iff hn).mpr fun i =>
            ((le_abs_self _).trans (hU_le i)).trans
              (Finset.single_le_sum (f := fun j => |(A *ᵥ p.1) j| + c * |p.2 j|)
                (fun _ _ => by positivity) (Finset.mem_univ i))
      dsimp only [Pi.add_apply]
      constructor
      · linarith [(abs_le.mp hmax_le).1, abs_nonneg (Real.log (n : ℝ) / β)]
      · linarith [(abs_le.mp hmax_le).2, le_abs_self (Real.log (n : ℝ) / β)]
    have hΦ_deriv : ∀ θ : ℝ, HasDerivAt Φ (∫ p, F' θ p ∂μ) θ := by
      intro θ
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
        (Filter.Eventually.of_forall fun t => (hlse_cont.comp (hU_cont t)).aestronglyMeasurable)
        (hlse_int θ)
        ((continuous_finsetSum Finset.univ fun i _ =>
          ((hwt_cont i).comp (hU_cont θ)).mul ((continuous_apply i).comp (hU'_cont θ))).aestronglyMeasurable)
        (ae_of_all _ fun p t _ => ?_)
        hbound_int
        (ae_of_all _ fun p t _ => ?_)).2
      · rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (wt_pos hn β _ i).le]
        refine (mul_le_of_le_one_left (abs_nonneg _) (wt_le_one hn β _ i)).trans ?_
        dsimp [U']
        calc |-Real.sin t * (A *ᵥ p.1) i + Real.cos t * (c * p.2 i)|
            ≤ |-Real.sin t * (A *ᵥ p.1) i| + |Real.cos t * (c * p.2 i)| := abs_add_le _ _
          _ = |Real.sin t| * |(A *ᵥ p.1) i| + |Real.cos t| * (c * |p.2 i|) := by
              rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hc_pos]
          _ ≤ 1 * |(A *ᵥ p.1) i| + 1 * (c * |p.2 i|) :=
              add_le_add (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (by positivity))
          _ = |(A *ᵥ p.1) i| + c * |p.2 i| := by ring
      · refine hasDerivAt_lse_comp hn hβ (u := fun s => U s p) (d := U' t p) (fun i => ?_)
        dsimp [U, U']
        exact ((Real.hasDerivAt_cos t).mul_const ((A *ᵥ p.1) i)).add
          ((Real.hasDerivAt_sin t).mul_const (c * p.2 i))
    have hΦ'_nonpos : ∀ θ ∈ Set.Icc (0 : ℝ) (π / 2), ∫ p, F' θ p ∂μ ≤ 0 := by
      intro θ hθ
      have hsc : 0 ≤ Real.sin θ * Real.cos θ :=
        mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
      have hterm_z_int : ∀ i k, Integrable
          (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 k * wt β (U θ p) i) μ := by
        intro i k
        refine Integrable.mono'
          ((integrable_abs_coord_stdPi k).comp_fst (ν := stdPi n))
          (((continuous_apply k).comp continuous_fst).mul ((hwt_cont i).comp (hU_cont θ))).aestronglyMeasurable ?_
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_pos hn β _ i).le]
        exact mul_le_of_le_one_right (abs_nonneg _) (wt_le_one hn β _ i)
      have hterm_w_int : ∀ i, Integrable
          (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 i * wt β (U θ p) i) μ := by
        intro i
        refine Integrable.mono'
          ((integrable_abs_coord_stdPi i).comp_snd (μ := stdPi n))
          (((continuous_apply i).comp continuous_snd).mul ((hwt_cont i).comp (hU_cont θ))).aestronglyMeasurable ?_
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_pos hn β _ i).le]
        exact mul_le_of_le_one_right (abs_nonneg _) (wt_le_one hn β _ i)
      have hwt_prod_int : ∀ i j, Integrable (fun p => wt β (U θ p) i * wt β (U θ p) j) μ := by
        intro i j
        refine Integrable.mono' (integrable_const (1 : ℝ))
          (((hwt_cont i).comp (hU_cont θ)).mul ((hwt_cont j).comp (hU_cont θ))).aestronglyMeasurable ?_
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_pos hn β _ i).le (wt_pos hn β _ j).le)]
        exact mul_le_one₀ (wt_le_one hn β _ i) (wt_pos hn β _ j).le (wt_le_one hn β _ j)
      have hwt_int : ∀ i, Integrable (fun p => wt β (U θ p) i) μ := by
        intro i
        refine Integrable.mono' (integrable_const (1 : ℝ))
          ((hwt_cont i).comp (hU_cont θ)).aestronglyMeasurable ?_
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_of_nonneg (wt_pos hn β _ i).le]
        exact wt_le_one hn β _ i
      have hstein_z : ∀ i k,
          ∫ p, p.1 k * wt β (U θ p) i ∂μ =
            ∫ p, β * Real.cos θ * (wt β (U θ p) i * A i k -
              wt β (U θ p) i * ∑ j : Fin n, wt β (U θ p) j * A j k) ∂μ := by
        intro i k
        have hrhs_int : Integrable (fun p =>
            β * Real.cos θ * (wt β (U θ p) i * A i k -
              wt β (U θ p) i * ∑ j : Fin n, wt β (U θ p) j * A j k)) μ := by
          refine (((hwt_int i).mul_const (A i k)).sub ?_).const_mul (β * Real.cos θ)
          have : (fun p => wt β (U θ p) i * ∑ j : Fin n, wt β (U θ p) j * A j k) =
              fun p => ∑ j : Fin n, (wt β (U θ p) i * wt β (U θ p) j) * A j k := by
            ext p; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [this]
          exact integrable_finsetSum Finset.univ fun j _ => (hwt_prod_int i j).mul_const (A j k)
        rw [integral_prod_symm _ (hterm_z_int i k), integral_prod_symm _ hrhs_int]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        have hst := stein_stdPi_mulVec hn hβ (fun j => Real.sin θ * (c * w j)) (Real.cos θ • A) i k
        have hUeq : ∀ z, (fun j => Real.sin θ * (c * w j) + ((Real.cos θ • A) *ᵥ z) j) = U θ (z, w) := by
          intro z; ext j
          simp only [U, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hUeq, Matrix.smul_apply, smul_eq_mul] at hst
        dsimp only
        rw [hst]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only
        have hsum_f : ∑ j : Fin n, wt β (U θ (z, w)) j * (Real.cos θ * A j k) =
            Real.cos θ * ∑ j : Fin n, wt β (U θ (z, w)) j * A j k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_f]; ring
      have hstein_w : ∀ i,
          ∫ p, p.2 i * wt β (U θ p) i ∂μ =
            ∫ p, β * (Real.sin θ * c) * (wt β (U θ p) i - wt β (U θ p) i * wt β (U θ p) i) ∂μ := by
        intro i
        have hrhs_int : Integrable (fun p =>
            β * (Real.sin θ * c) * (wt β (U θ p) i - wt β (U θ p) i * wt β (U θ p) i)) μ :=
          ((hwt_int i).sub (hwt_prod_int i i)).const_mul _
        rw [integral_prod _ (hterm_w_int i), integral_prod _ hrhs_int]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        have hst := stein_stdPi_mulVec hn hβ (fun j => Real.cos θ * (A *ᵥ z) j)
          ((Real.sin θ * c) • (1 : Matrix (Fin n) (Fin n) ℝ)) i i
        have hUeq : ∀ w, (fun j => Real.cos θ * (A *ᵥ z) j +
            (((Real.sin θ * c) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w) j) = U θ (z, w) := by
          intro w; ext j
          simp only [U, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hUeq] at hst
        dsimp only
        rw [hst]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only
        have h1 : (((Real.sin θ * c) • (1 : Matrix (Fin n) (Fin n) ℝ)) i i) = Real.sin θ * c := by
          simp
        have h2 : ∑ j : Fin n, wt β (U θ (z, w)) j *
            (((Real.sin θ * c) • (1 : Matrix (Fin n) (Fin n) ℝ)) j i) =
            wt β (U θ (z, w)) i * (Real.sin θ * c) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Matrix.one_apply_ne hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [h1, h2]; ring
      have hF'_eq : ∀ p, F' θ p =
          (∑ i : Fin n, ∑ k : Fin n, (-Real.sin θ * A i k) * (p.1 k * wt β (U θ p) i)) +
          (∑ i : Fin n, (Real.cos θ * c) * (p.2 i * wt β (U θ p) i)) := by
        intro p
        dsimp [F', U']
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => by ring
        · ring
      have hint_lhs1 : ∀ i k, Integrable (fun p =>
          (-Real.sin θ * A i k) * (β * Real.cos θ * (wt β (U θ p) i * A i k -
            wt β (U θ p) i * ∑ j : Fin n, wt β (U θ p) j * A j k))) μ := by
        intro i k
        refine (((hwt_int i).mul_const (A i k)).sub ?_).const_mul _ |>.const_mul _
        have : (fun p => wt β (U θ p) i * ∑ j : Fin n, wt β (U θ p) j * A j k) =
            fun p => ∑ j : Fin n, (wt β (U θ p) i * wt β (U θ p) j) * A j k := by
          ext p; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]; exact integrable_finsetSum Finset.univ fun j _ => (hwt_prod_int i j).mul_const _
      have hint_lhs2 : ∀ i, Integrable (fun p =>
          (Real.cos θ * c) * (β * (Real.sin θ * c) *
            (wt β (U θ p) i - wt β (U θ p) i * wt β (U θ p) i))) μ := fun i =>
        (((hwt_int i).sub (hwt_prod_int i i)).const_mul _).const_mul _
      have hcomb :
          ∫ p, F' θ p ∂μ =
          ∫ p, (β * (Real.sin θ * Real.cos θ) / 2) *
            ∑ i : Fin n, ∑ j : Fin n,
              ((if i = j then (0 : ℝ) else a ^ 2) - ∑ k : Fin n, (A i k - A j k) ^ 2) *
                (wt β (U θ p) i * wt β (U θ p) j) ∂μ := by
        calc ∫ p, F' θ p ∂μ
            = (∑ i : Fin n, ∑ k : Fin n, (-Real.sin θ * A i k) *
                ∫ p, p.1 k * wt β (U θ p) i ∂μ) +
              (∑ i : Fin n, (Real.cos θ * c) * ∫ p, p.2 i * wt β (U θ p) i ∂μ) := by
                simp_rw [hF'_eq]
                rw [integral_add
                  (integrable_finsetSum Finset.univ fun i _ =>
                    integrable_finsetSum Finset.univ fun k _ => (hterm_z_int i k).const_mul _)
                  (integrable_finsetSum Finset.univ fun i _ => (hterm_w_int i).const_mul _)]
                rw [integral_finsetSum Finset.univ fun i _ =>
                      integrable_finsetSum Finset.univ fun k _ => (hterm_z_int i k).const_mul _,
                    integral_finsetSum Finset.univ fun i _ => (hterm_w_int i).const_mul _]
                congr 1
                · refine Finset.sum_congr rfl fun i _ => ?_
                  rw [integral_finsetSum Finset.univ fun k _ => (hterm_z_int i k).const_mul _]
                  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
                · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
          _ = (∑ i : Fin n, ∑ k : Fin n, ∫ p, (-Real.sin θ * A i k) *
                (β * Real.cos θ * (wt β (U θ p) i * A i k -
                  wt β (U θ p) i * ∑ j : Fin n, wt β (U θ p) j * A j k)) ∂μ) +
              (∑ i : Fin n, ∫ p, (Real.cos θ * c) *
                (β * (Real.sin θ * c) * (wt β (U θ p) i - wt β (U θ p) i * wt β (U θ p) i)) ∂μ) := by
                simp_rw [hstein_z, hstein_w, ← integral_const_mul]
          _ = (∫ p, ∑ i : Fin n, ∑ k : Fin n, (-Real.sin θ * A i k) *
                (β * Real.cos θ * (wt β (U θ p) i * A i k -
                  wt β (U θ p) i * ∑ j : Fin n, wt β (U θ p) j * A j k)) ∂μ) +
              (∫ p, ∑ i : Fin n, (Real.cos θ * c) *
                (β * (Real.sin θ * c) * (wt β (U θ p) i - wt β (U θ p) i * wt β (U θ p) i)) ∂μ) := by
                congr 1
                · have h1 : ∀ i, ∑ k : Fin n, ∫ p, (-Real.sin θ * A i k) *
                      (β * Real.cos θ * (wt β (U θ p) i * A i k -
                        wt β (U θ p) i * ∑ j : Fin n, wt β (U θ p) j * A j k)) ∂μ =
                    ∫ p, ∑ k : Fin n, (-Real.sin θ * A i k) *
                      (β * Real.cos θ * (wt β (U θ p) i * A i k -
                        wt β (U θ p) i * ∑ j : Fin n, wt β (U θ p) j * A j k)) ∂μ :=
                    fun i => (integral_finsetSum Finset.univ fun k _ => hint_lhs1 i k).symm
                  simp_rw [h1]
                  exact (integral_finsetSum Finset.univ fun i _ =>
                    integrable_finsetSum Finset.univ fun k _ => hint_lhs1 i k).symm
                · exact (integral_finsetSum Finset.univ fun i _ => hint_lhs2 i).symm
          _ = ∫ p, ((∑ i : Fin n, ∑ k : Fin n, (-Real.sin θ * A i k) *
                (β * Real.cos θ * (wt β (U θ p) i * A i k -
                  wt β (U θ p) i * ∑ j : Fin n, wt β (U θ p) j * A j k))) +
              (∑ i : Fin n, (Real.cos θ * c) *
                (β * (Real.sin θ * c) * (wt β (U θ p) i - wt β (U θ p) i * wt β (U θ p) i)))) ∂μ :=
                (integral_add
                  (integrable_finsetSum Finset.univ fun i _ =>
                    integrable_finsetSum Finset.univ fun k _ => hint_lhs1 i k)
                  (integrable_finsetSum Finset.univ fun i _ => hint_lhs2 i)).symm
          _ = _ := by
                refine integral_congr_ae (ae_of_all _ fun p => ?_)
                exact interpolation_algebra A (wt β (U θ p)) (sum_wt_eq_one hn β (U θ p))
                  β (Real.sin θ) (Real.cos θ) c a hc_sq
      rw [hcomb]
      refine integral_nonpos_of_ae (ae_of_all _ fun p => ?_)
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg (wt_pos hn β _ i).le (wt_pos hn β _ j).le)
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ↓reduceIte]; linarith [hsep i j hij]
    have hanti : AntitoneOn Φ (Set.Icc 0 (π / 2)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
        (continuous_iff_continuousAt.mpr fun t => (hΦ_deriv t).continuousAt).continuousOn
        (fun t _ => (hΦ_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hΦ_deriv t).deriv]
          exact hΦ'_nonpos t (interior_subset ht))
    have hle_Φ : Φ (π / 2) ≤ Φ 0 :=
      hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
    have hΦ_pi2 : Φ (π / 2) = ∫ w, lse β (fun i => c * w i) ∂(stdPi n) := by
      dsimp [Φ, U, μ]
      have hsimp : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
          lse β (fun i => Real.cos (π / 2) * (A *ᵥ p.1) i + Real.sin (π / 2) * (c * p.2 i)) =
          lse β (fun i => c * p.2 i) := by
        intro p; congr 1; ext i; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp_rw [hsimp]
      rw [integral_prod _ (by
        have := hlse_int (π / 2)
        simpa [U, Real.cos_pi_div_two, Real.sin_pi_div_two] using this)]
      simp [integral_const]
    have hΦ_0 : Φ 0 = ∫ z, lse β (A *ᵥ z) ∂(stdPi n) := by
      dsimp [Φ, U, μ]
      have hsimp : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
          lse β (fun i => Real.cos 0 * (A *ᵥ p.1) i + Real.sin 0 * (c * p.2 i)) =
          lse β (A *ᵥ p.1) := by
        intro p; congr 1; ext i; simp [Real.cos_zero, Real.sin_zero]
      simp_rw [hsimp]
      rw [integral_prod _ (by
        have := hlse_int 0
        simpa [U, Real.cos_zero, Real.sin_zero] using this)]
      simp [integral_const]
    rw [hΦ_pi2, hΦ_0] at hle_Φ
    have hint_lse_cw : Integrable (fun w : Fin n → ℝ => lse β (fun i => c * w i)) (stdPi n) := by
      refine Integrable.mono'
        (((integrable_vecMax_stdPi hn).abs.const_mul c).add (integrable_const |Real.log (n : ℝ) / β|))
        (hlse_cont.comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))).aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_le]
      have hcm : vecMax hn (fun i => c * w i) = c * vecMax hn w :=
        vecMax_const_mul hn hc_pos.le w
      have hlo := vecMax_le_lse hn hβ (fun i => c * w i)
      have hhi := lse_le_vecMax_add hn hβ (fun i => c * w i)
      rw [hcm] at hlo hhi
      dsimp only [Pi.add_apply]
      constructor
      · linarith [mul_le_mul_of_nonneg_left (neg_abs_le (vecMax hn w)) hc_pos.le,
          abs_nonneg (Real.log (n : ℝ) / β)]
      · linarith [mul_le_mul_of_nonneg_left (le_abs_self (vecMax hn w)) hc_pos.le,
          le_abs_self (Real.log (n : ℝ) / β)]
    have hint_lse_Az : Integrable (fun z : Fin n → ℝ => lse β (A *ᵥ z)) (stdPi n) := by
      refine Integrable.mono'
        (hint_max_Az.abs.add (integrable_const |Real.log (n : ℝ) / β|))
        (hlse_cont.comp hcont_Az).aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_le]
      have hlo := vecMax_le_lse hn hβ (A *ᵥ z)
      have hhi := lse_le_vecMax_add hn hβ (A *ᵥ z)
      dsimp only [Pi.add_apply]
      constructor
      · linarith [neg_abs_le (vecMax hn (A *ᵥ z)), abs_nonneg (Real.log (n : ℝ) / β)]
      · linarith [le_abs_self (vecMax hn (A *ᵥ z)), le_abs_self (Real.log (n : ℝ) / β)]
    have hlo_int : c * ∫ w, vecMax hn w ∂(stdPi n) ≤ ∫ w, lse β (fun i => c * w i) ∂(stdPi n) := by
      rw [← integral_const_mul]
      refine integral_mono ((integrable_vecMax_stdPi hn).const_mul c) hint_lse_cw fun w => ?_
      rw [← vecMax_const_mul hn hc_pos.le w]
      exact vecMax_le_lse hn hβ (fun i => c * w i)
    have hhi_int : ∫ z, lse β (A *ᵥ z) ∂(stdPi n) ≤
        ∫ z, vecMax hn (A *ᵥ z) ∂(stdPi n) + Real.log (n : ℝ) / β := by
      have h1 : ∫ z, lse β (A *ᵥ z) ∂(stdPi n) ≤
          ∫ z, (vecMax hn (A *ᵥ z) + Real.log (n : ℝ) / β) ∂(stdPi n) :=
        integral_mono hint_lse_Az (hint_max_Az.add (integrable_const _))
          (fun z => lse_le_vecMax_add hn hβ (A *ᵥ z))
      rw [integral_add hint_max_Az (integrable_const _), integral_const] at h1
      simpa using h1
    exact hlo_int.trans (hle_Φ.trans hhi_int)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  let β : ℝ := (Real.log (n : ℝ) + 1) / ε
  have hβ : 0 < β := by positivity
  have hle := hbeta β hβ
  have hdiv : Real.log (n : ℝ) / β ≤ ε := by
    dsimp [β]
    rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-! ### Part 1: Reduction of any centered Gaussian vector `X` to `A *ᵥ Z` -/

private lemma hasGaussianLaw_representation {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → (Fin n → ℝ))
    (hX : HasGaussianLaw X P) (hmean : ∀ i : Fin n, ∫ ω, X ω i ∂P = 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      P.map X = (stdPi n).map (fun z : Fin n → ℝ => A *ᵥ z) ∧
      ∀ i j : Fin n, ∑ k : Fin n, (A i k - A j k) ^ 2 = ∫ ω, (X ω i - X ω j) ^ 2 ∂P := by
  let toE : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω => toE (X ω)
  have hY : HasGaussianLaw Y P := hX.map_equiv_fun toE
  have := hY.isGaussian_map
  have hXi_mem : ∀ i : Fin n, MemLp (fun ω => X ω i) 2 P := fun i =>
    (hX.map_fun (ContinuousLinearMap.proj (R := ℝ) i)).memLp_two
  have hXi_int : ∀ i : Fin n, Integrable (fun ω => X ω i) P := fun i =>
    (hX.map_fun (ContinuousLinearMap.proj (R := ℝ) i)).integrable
  have hXij_int : ∀ i j : Fin n, Integrable (fun ω => X ω i * X ω j) P := fun i j =>
    (hXi_mem i).integrable_mul (hXi_mem j)
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂P
  have hS_psd : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j; simp [S, mul_comm]
    · have hsum : star v ⬝ᵥ S *ᵥ v = ∫ ω, (∑ i : Fin n, v i * X ω i) ^ 2 ∂P := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, S, Matrix.of_apply]
        have h1 : ∀ ω, (∑ i : Fin n, v i * X ω i) ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n, v i * (v j * (X ω i * X ω j)) := by
          intro ω
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        rw [integral_finsetSum Finset.univ fun i _ =>
          integrable_finsetSum Finset.univ fun j _ => ((hXij_int i j).const_mul _).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum Finset.univ fun j _ => ((hXij_int i j).const_mul _).const_mul _]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_const_mul]; ring
      rw [hsum]
      exact integral_nonneg fun ω => sq_nonneg _
  have hmap_eq : P.map Y = multivariateGaussian 0 S := by
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [integral_id_multivariateGaussian]
      have hY_int : Integrable Y P := hY.integrable
      change ∫ y : EuclideanSpace ℝ (Fin n), id y ∂(P.map Y) = 0
      rw [integral_map hY.aemeasurable measurable_id.aestronglyMeasurable]
      simp only [id_eq]
      ext i
      have hcoord : (∫ ω, Y ω ∂P) i = ∫ ω, (EuclideanSpace.proj i) (Y ω) ∂P := by
        rw [ContinuousLinearMap.integral_comp_comm _ hY_int]; rfl
      rw [hcoord]
      simpa [Y, toE] using hmean i
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis fun i j => ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := P.map Y)),
        covarianceBilin_multivariateGaussian hS_psd]
      have hbi : ∀ k : Fin n, (fun u : EuclideanSpace ℝ (Fin n) =>
          ⟪(EuclideanSpace.basisFun (Fin n) ℝ).toBasis k, u⟫) = fun u => u k := by
        intro k; ext u; simp [PiLp.inner_apply]
      simp_rw [hbi]
      rw [covariance_map (by fun_prop) (by fun_prop) hY.aemeasurable]
      have hcomp : ∀ k, (fun u : EuclideanSpace ℝ (Fin n) => u k) ∘ Y = fun ω => X ω k := by
        intro k; ext ω; rfl
      simp_rw [hcomp]
      rw [covariance_eq_sub (hXi_mem i) (hXi_mem j), hmean i, hmean j, mul_zero, sub_zero]
      simp [S]
  let A : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
  have hA_symm : A.IsHermitian := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hA_sq : A * A = S := CFC.sqrt_mul_sqrt_self S hS_psd.nonneg
  refine ⟨A, ?_, ?_⟩
  · have hX_eq : X = toE.symm ∘ Y := by ext ω i; rfl
    rw [hX_eq, ← AEMeasurable.map_map_of_aemeasurable toE.symm.continuous.measurable.aemeasurable hY.aemeasurable, hmap_eq]
    unfold multivariateGaussian
    rw [← map_pi_eq_stdGaussian (ι := Fin n)]
    change (((stdPi n).map (WithLp.toLp 2)).map (fun x => 0 + toEuclideanCLM (𝕜 := ℝ) A x)).map toE.symm =
      (stdPi n).map (fun z => A *ᵥ z)
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext z i
    have hrepr : (⇑((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr (WithLp.toLp 2 z)) : Fin n → ℝ) = z := by
      ext k
      simp [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    simp [toE, toEuclideanCLM, Matrix.toLin_apply, Pi.single_apply, hrepr]
  · intro i j
    have hAA : ∀ u v : Fin n, ∑ k : Fin n, A u k * A v k = S u v := by
      intro u v
      have h1 : (A * A) u v = S u v := congrFun (congrFun hA_sq u) v
      rw [Matrix.mul_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsym : A v k = A k v := by
        have := congrFun (congrFun hA_symm.eq k) v
        simpa [Matrix.conjTranspose_apply] using this
      rw [hsym]
    have h1 : ∑ k : Fin n, (A i k - A j k) ^ 2 = S i i + S j j - 2 * S i j := by
      have hk : ∀ k, (A i k - A j k) ^ 2 = A i k * A i k + A j k * A j k - 2 * (A i k * A j k) :=
        fun k => by ring
      simp_rw [hk, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hAA]
    have h2 : ∫ ω, (X ω i - X ω j) ^ 2 ∂P = S i i + S j j - 2 * S i j := by
      have hsq : ∀ ω, (X ω i - X ω j) ^ 2 =
          (X ω i * X ω i + X ω j * X ω j) - 2 * (X ω i * X ω j) :=
        fun ω => by ring
      simp_rw [hsq]
      have hadd : Integrable (fun ω => X ω i * X ω i + X ω j * X ω j) P :=
        (hXij_int i i).add (hXij_int j j)
      have hmul : Integrable (fun ω => 2 * (X ω i * X ω j)) P :=
        (hXij_int i j).const_mul 2
      rw [integral_sub hadd hmul, integral_add (hXij_int i i) (hXij_int j j), integral_const_mul]
      simp [S]
    rw [h1, h2]

end OMA.P_mo_485785

open MeasureTheory ProbabilityTheory Matrix OMA.P_mo_485785 in
theorem OMA.solution : type_of% @OMA.S_mo_485785.main := by
  refine ⟨1 / 200, by norm_num, ?_⟩
  intro n hn Ω _ P _ X hX hmean a ha hsep
  obtain ⟨A, hmap, hdist⟩ := hasGaussianLaw_representation P X hX hmean
  have hsepA : ∀ i j : Fin n, i ≠ j → a ^ 2 ≤ ∑ k : Fin n, (A i k - A j k) ^ 2 := fun i j hij => by
    rw [hdist i j]; exact hsep i j hij
  have hcmp := sudakov_fernique_stdPi hn A ha hsepA
  have hstd := stdPi_max_lower hn
  have heq : ∫ ω, Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => X ω i) ∂P =
      ∫ z, vecMax hn (A *ᵥ z) ∂(stdPi n) := by
    change ∫ ω, vecMax hn (X ω) ∂P = ∫ z, vecMax hn (A *ᵥ z) ∂(stdPi n)
    rw [← integral_map hX.aemeasurable (continuous_vecMax hn).aestronglyMeasurable, hmap,
      integral_map (continuous_pi fun i => continuous_mulVec_coord A i).measurable.aemeasurable
        (continuous_vecMax hn).aestronglyMeasurable]
  rw [heq]
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
  have hconst : (1 / 200 : ℝ) * a ≤ (a / Real.sqrt 2) * (1 / 76) := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
      exact hsqrt2
    calc (1 / 200 : ℝ) * a ≤ (1 / 152 : ℝ) * a := by linarith
      _ = a * (1 / 2) * (1 / 76) := by ring
      _ ≤ a * (Real.sqrt 2)⁻¹ * (1 / 76) := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left h1 ha.le
      _ = (a / Real.sqrt 2) * (1 / 76) := by rw [div_eq_mul_inv]; ring
  calc (1 / 200 : ℝ) * a * Real.sqrt (Real.log (n : ℝ))
      ≤ (a / Real.sqrt 2) * (1 / 76) * Real.sqrt (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)
    _ = (a / Real.sqrt 2) * ((1 / 76) * Real.sqrt (Real.log (n : ℝ))) := by ring
    _ ≤ (a / Real.sqrt 2) * ∫ w, vecMax hn w ∂(stdPi n) :=
        mul_le_mul_of_nonneg_left hstd (by positivity)
    _ ≤ ∫ z, vecMax hn (A *ᵥ z) ∂(stdPi n) := hcmp
