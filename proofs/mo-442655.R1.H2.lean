import OMAReductions.R_mo_442655_R1

-- Credit: @chenran818
open Matrix OMA.S_mo_442655

private theorem euclid_sq_dot {n : ℕ} (x : Fin n → ℂ) :
    euclid x ^ 2 = (star x ⬝ᵥ x).re := by
  unfold euclid
  rw [PiLp.norm_sq_eq_of_L2]
  have h : star x ⬝ᵥ x = ∑ i, (Complex.normSq (x i) : ℂ) := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i hi
    rw [Pi.star_apply,mul_comm]
    exact Complex.mul_conj (x i)
  rw [h,← Complex.ofReal_sum]
  simp only [Complex.ofReal_re, ← Complex.sq_norm]

private theorem ustar_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Mat n)ᴴ * (U : Mat n) = 1 := by
  exact congrArg Subtype.val (Unitary.star_mul_self U)

private theorem u_mul_star {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Mat n) * (U : Mat n)ᴴ = 1 := by
  exact congrArg Subtype.val (Unitary.mul_star_self U)

private theorem euclid_nonneg {n : ℕ} (x : Fin n → ℂ) : 0 ≤ euclid x := norm_nonneg _

private theorem euclid_pos {n : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0) : 0 < euclid x := by
  unfold euclid
  exact norm_pos_iff.mpr (by
    intro h
    apply hx
    exact congrArg (WithLp.ofLp ∘ id) h)

private theorem euclid_unitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (x : Fin n → ℂ) :
    euclid ((U : Mat n) *ᵥ x) = euclid x := by
  have h : star ((U : Mat n) *ᵥ x) ⬝ᵥ ((U : Mat n) *ᵥ x) = star x ⬝ᵥ x := by
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,ustar_mul,Matrix.one_mulVec]
  have hs : euclid ((U : Mat n) *ᵥ x)^2 = euclid x^2 := by
    rw [euclid_sq_dot,euclid_sq_dot,h]
  apply le_antisymm
  · exact (pow_le_pow_iff_left₀ (euclid_nonneg _) (euclid_nonneg _) (by decide : 2 ≠ 0)).mp hs.le
  · exact (pow_le_pow_iff_left₀ (euclid_nonneg _) (euclid_nonneg _) (by decide : 2 ≠ 0)).mp hs.ge

private theorem euclid_smul {n : ℕ} (a : ℂ) (x : Fin n → ℂ) :
    euclid (a • x) = ‖a‖ * euclid x := by
  simp [euclid,WithLp.toLp_smul,norm_smul]

private theorem star_I_smul {n : ℕ} (x : Fin n → ℂ) :
    star (Complex.I • x) = (-Complex.I) • star x := by
  ext i
  simp [Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul,Complex.star_def,mul_comm]

private theorem universal_lower {n : ℕ} (hn : 0 < n) (m : ℝ) (hm : 0 ≤ m)
    (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (hbound : ∀ x : Fin n → ℂ,
      euclid ((U : Mat n) *ᵥ x - (V : Mat n) *ᵥ star x) ≤ m * euclid x) :
    Real.sqrt 2 ≤ m := by
  let x : Fin n → ℂ := fun _ => 1
  have hx : x ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0,hn⟩
    simp [x] at h0
  have hstar : star x = x := by ext i; simp [x,Pi.star_apply]
  let a := (U : Mat n) *ᵥ x
  let b := (V : Mat n) *ᵥ x
  have hminus : euclid (a-b) ≤ m*euclid x := by simpa only [a,b,hstar] using hbound x
  have hplus : euclid (a+b) ≤ m*euclid x := by
    have h := hbound (Complex.I • x)
    rw [star_I_smul,hstar,Matrix.mulVec_smul,Matrix.mulVec_smul,neg_smul,sub_neg_eq_add,
      ← smul_add,euclid_smul,euclid_smul,Complex.norm_I,one_mul,one_mul] at h
    exact h
  have hpar : euclid (a+b)^2 + euclid (a-b)^2 = 4*(euclid x)^2 := by
    have h := parallelogram_law_with_norm ℂ
      (WithLp.toLp 2 a : EuclideanSpace ℂ (Fin n)) (WithLp.toLp 2 b : EuclideanSpace ℂ (Fin n))
    rw [← WithLp.toLp_add,← WithLp.toLp_sub] at h
    change euclid (a+b)^2+euclid (a-b)^2 = 2*(euclid a^2+euclid b^2) at h
    rw [show euclid a = euclid x from euclid_unitary U x,
        show euclid b = euclid x from euclid_unitary V x] at h
    nlinarith only [h]
  have h1 := pow_le_pow_left₀ (euclid_nonneg _) hminus 2
  have h2 := pow_le_pow_left₀ (euclid_nonneg _) hplus 2
  have hxp := euclid_pos hx
  rw [mul_pow] at h1 h2
  have hh : 2*(euclid x)^2 ≤ m^2*(euclid x)^2 := by linarith only [hpar,h1,h2]
  have hm2 : 2 ≤ m^2 := le_of_mul_le_mul_right hh (by positivity)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg 2) hm (by decide : 2 ≠ 0)).mp (by rw [hs]; exact hm2)

private theorem odd_anti_eigen {n : ℕ} (hn : Odd n)
    (B : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ x : Fin n → ℂ, x ≠ 0 ∧ (B : Mat n) *ᵥ star x = -x := by
  let M : Mat n := (B : Mat n)-(B : Mat n)ᵀ
  have hM : Mᵀ = -M := by simp [M,Matrix.transpose_sub,neg_sub]
  have hdet : M.det = 0 := by
    have h := congrArg Matrix.det hM
    rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul] at h
    linear_combination h / 2
  obtain ⟨z,hz,hMz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  change ((B : Mat n)-(B : Mat n)ᵀ) *ᵥ z = 0 at hMz
  rw [Matrix.sub_mulVec,sub_eq_zero] at hMz
  let w := (B : Mat n) *ᵥ z
  let v := star z
  have hw : w = z ᵥ* (B : Mat n) := by
    rw [← Matrix.vecMul_transpose ((B : Mat n)ᵀ), Matrix.transpose_transpose] at hMz
    exact hMz
  have hs : star w = (B : Mat n)ᴴ *ᵥ v := by rw [hw,Matrix.star_vecMul]
  have hAw : (B : Mat n) *ᵥ star w = v := by
    rw [hs,Matrix.mulVec_mulVec,u_mul_star,Matrix.one_mulVec]
  have hAv : (B : Mat n) *ᵥ star v = w := by simp [v,w]
  by_cases he : w = v
  · have hv : v ≠ 0 := by simpa [v] using hz
    have hI : Complex.I • v ≠ 0 := smul_ne_zero Complex.I_ne_zero hv
    refine ⟨Complex.I • v,hI,?_⟩
    rw [star_I_smul,Matrix.mulVec_smul,hAv,he,neg_smul]
  · refine ⟨w-v,sub_ne_zero.mpr he,?_⟩
    rw [star_sub,Matrix.mulVec_sub,hAw,hAv,neg_sub]

private theorem odd_lower {n : ℕ} (hn : Odd n) (m : ℝ)
    (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (hbound : ∀ x : Fin n → ℂ,
      euclid ((U : Mat n) *ᵥ x - (V : Mat n) *ᵥ star x) ≤ m * euclid x) :
    2 ≤ m := by
  let B : Matrix.unitaryGroup (Fin n) ℂ := star U * V
  have hUB : (U : Mat n)*(B : Mat n) = (V : Mat n) := by
    change (U : Mat n)*((U : Mat n)ᴴ*(V : Mat n)) = (V : Mat n)
    rw [← Matrix.mul_assoc,u_mul_star,one_mul]
  obtain ⟨x,hx,he⟩ := odd_anti_eigen hn B
  have he' : (V : Mat n) *ᵥ star x = -((U : Mat n) *ᵥ x) := by
    rw [← hUB,← Matrix.mulVec_mulVec,he,Matrix.mulVec_neg]
  have hb := hbound x
  rw [he',sub_neg_eq_add,← two_smul ℂ,euclid_smul,euclid_unitary] at hb
  have hn2 : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [hn2] at hb
  exact le_of_mul_le_mul_right hb (euclid_pos hx)

theorem OMA.solution : OMA.R_mo_442655_R1.H2 := by
  intro n hn m hm
  obtain ⟨hm,U,V,hbound⟩ := hm
  by_cases he : Even n
  · rw [if_pos he]
    exact universal_lower hn m hm U V hbound
  · rw [if_neg he]
    exact odd_lower (Nat.not_even_iff_odd.mp he) m U V hbound
