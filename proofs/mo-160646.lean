import OMAStatements.S_mo_160646

open OMA.S_mo_160646

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160646.main) := by
  intro h
  obtain ⟨g, hg⟩ := h
  set r : ℝ := -2 + Real.sqrt 3 with hr
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hrpoly : r ^ 2 + 4 * r + 1 = 0 := by
    rw [hr]; nlinarith
  have hrneg : r < 0 := by
    have : Real.sqrt 3 < 2 := by nlinarith
    rw [hr]; linarith
  have hrgt : -1 < r := by
    have : 1 < Real.sqrt 3 := by nlinarith
    rw [hr]; linarith
  have hrne : r ≠ 0 := by
    intro h0
    have : Real.sqrt 3 = 2 := by rw [hr] at h0; linarith
    nlinarith
  have hpolyC : (r : ℂ) ^ 2 + 4 * (r : ℂ) + 1 = 0 := by
    have hcast := congrArg (fun x : ℝ => (x : ℂ)) hrpoly
    push_cast at hcast
    linear_combination hcast
  have hnum : (r : ℂ) * (1 + 4 * (r : ℂ) + (r : ℂ) ^ 2) = 0 := by
    have : 1 + 4 * (r : ℂ) + (r : ℂ) ^ 2 = 0 := by linear_combination hpolyC
    rw [this, mul_zero]
  have hz0 : liNegThree (r : ℂ) = 0 := by
    simp only [liNegThree]
    rw [show (r : ℂ) * (1 + 4 * (r : ℂ) + (r : ℂ) ^ 2) = 0 from hnum, zero_div]
  have hz0mem : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hrneg]
    linarith
  have h1 : g 0 = 0 := by
    have := hg 0 (by simp)
    simpa [liNegThree] using this
  have h2 : g 0 = (r : ℂ) := by
    have := hg (r : ℂ) hz0mem
    rwa [hz0] at this
  have hzero : (r : ℂ) = 0 := by rw [← h2, h1]
  have : r = 0 := by exact_mod_cast hzero
  exact hrne this
