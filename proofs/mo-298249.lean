import OMAStatements.S_mo_298249
import Mathlib

namespace OMA.S_mo_298249
open MeasureTheory Set
open scoped BigOperators

lemma cone_convex {n : ℕ} (Γ : ConvexCone ℝ (Fin n → ℝ)) :
    Convex ℝ (Γ : Set (Fin n → ℝ)) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · subst ha0
    have hb1 : b = 1 := by linarith
    rw [zero_smul, zero_add, hb1, one_smul]
    exact hy
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · subst hb0
    have ha1 : a = 1 := by linarith
    rw [ha1, one_smul, zero_smul, add_zero]
    exact hx
  · exact Γ.add_mem (Γ.smul_mem hapos hx) (Γ.smul_mem hbpos hy)

/-- An open convex cone containing 0 is everything. -/
lemma eq_univ_of_zero_mem {n : ℕ} (Γ : ConvexCone ℝ (Fin n → ℝ))
    (hopen : IsOpen (Γ : Set (Fin n → ℝ))) (h0 : (0 : Fin n → ℝ) ∈ Γ) :
    (Γ : Set (Fin n → ℝ)) = Set.univ := by
  ext z
  simp only [Set.mem_univ, iff_true]
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨ε, hε, hsub⟩ := hopen 0 h0
  have hε0 : (0:ℝ) < ε := hε
  have hden : (0:ℝ) < 2 * (1 + ‖z‖) := by positivity
  have hmem : (ε / (2 * (1 + ‖z‖))) • z ∈ Γ := by
    apply hsub
    rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [norm_nonneg z]
  have hsc : (0:ℝ) < 2 * (1 + ‖z‖) / ε := by positivity
  have hz : (2 * (1 + ‖z‖) / ε) • ((ε / (2 * (1 + ‖z‖))) • z) = z := by
    rw [smul_smul]
    have hcoef : (2 * (1 + ‖z‖) / ε) * (ε / (2 * (1 + ‖z‖))) = 1 := by field_simp
    rw [hcoef, one_smul]
  rw [← hz]
  exact Γ.smul_mem hsc hmem

end OMA.S_mo_298249

theorem OMA.solution : type_of% @OMA.S_mo_298249.main := by
  intro n hn Γ hopen hproper hsym horth x hx
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconv : Convex ℝ (Γ : Set (Fin n → ℝ)) := OMA.S_mo_298249.cone_convex Γ
  have hfac : ((n.factorial : ℝ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfacpos : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let z : Equiv.Perm (Fin n) → (Fin n → ℝ) := fun σ i => x (σ i)
  let w : Equiv.Perm (Fin n) → ℝ := fun _ => ((n.factorial : ℝ))⁻¹
  have hw0 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), 0 ≤ w σ := by
    intro σ _
    exact inv_nonneg.mpr (le_of_lt hfacpos)
  have hsumw : (∑ σ : Equiv.Perm (Fin n), w σ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hfac
  have hwpos : (0:ℝ) < ∑ σ : Equiv.Perm (Fin n), w σ := by rw [hsumw]; norm_num
  have hv : (Finset.univ : Finset (Equiv.Perm (Fin n))).centerMass w z ∈ Γ :=
    hconv.centerMass_mem hw0 hwpos (fun σ _ => hsym σ x hx)
  have hcenter : ∀ i : Fin n, (Finset.univ.centerMass w z) i
      = ((n.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin n), x (σ i) := by
    intro i
    rw [Finset.centerMass, hsumw, inv_one, one_smul]
    rw [show (∑ σ : Equiv.Perm (Fin n), w σ • z σ)
        = ((n.factorial : ℝ))⁻¹ • (∑ σ : Equiv.Perm (Fin n), z σ) from by
      rw [← Finset.smul_sum]]
    simp [z, Pi.smul_apply]
  have hA : ∀ i j : Fin n,
      (∑ σ : Equiv.Perm (Fin n), x (σ i)) = ∑ σ : Equiv.Perm (Fin n), x (σ j) := by
    intro i j
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
      (fun σ : Equiv.Perm (Fin n) => x (σ i))
      (fun σ : Equiv.Perm (Fin n) => x (σ j)) ?_
    intro σ
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hB : ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n), x (σ i)
      = (n.factorial : ℝ) * ∑ i : Fin n, x i := by
    rw [Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin n), (∑ i : Fin n, x (σ i)) = ∑ i : Fin n, x i :=
      fun σ => Equiv.sum_comp σ x
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hsumv : ∑ i : Fin n, (Finset.univ.centerMass w z) i = ∑ i : Fin n, x i := by
    calc ∑ i : Fin n, (Finset.univ.centerMass w z) i
        = ∑ i : Fin n, ((n.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin n), x (σ i) :=
          Finset.sum_congr rfl (fun i _ => hcenter i)
      _ = ((n.factorial : ℝ))⁻¹ * ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n), x (σ i) := by
          rw [Finset.mul_sum]
      _ = ((n.factorial : ℝ))⁻¹ * ((n.factorial : ℝ) * ∑ i : Fin n, x i) := by rw [hB]
      _ = ∑ i : Fin n, x i := by field_simp
  have hconst : ∀ i : Fin n, (Finset.univ.centerMass w z) i = (Finset.univ.centerMass w z) ⟨0, hn⟩ := by
    intro i
    rw [hcenter i, hcenter ⟨0, hn⟩, hA i ⟨0, hn⟩]
  set c : ℝ := (Finset.univ.centerMass w z) ⟨0, hn⟩ with hc
  have hv_eq : (Finset.univ.centerMass w z) = c • (fun _ : Fin n => (1:ℝ)) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_one, hc]
    exact hconst i
  have hnc : (n : ℝ) * c = ∑ i : Fin n, x i := by
    have h1 : ∑ i : Fin n, (Finset.univ.centerMass w z) i = ∑ i : Fin n, c :=
      Finset.sum_congr rfl (fun i _ => by rw [hconst i, hc])
    have h2 : ∑ i : Fin n, c = (n:ℝ) * c := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← h2, ← h1]
    exact hsumv
  by_contra hgoal
  have hle : ∑ i : Fin n, x i ≤ 0 := le_of_not_gt hgoal
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hc_le : c ≤ 0 := by nlinarith [hnc, hle, hnpos]
  rcases eq_or_lt_of_le hc_le with hc0 | hcneg
  · have h0mem : (0 : Fin n → ℝ) ∈ Γ := by
      have hzero : (Finset.univ.centerMass w z) = 0 := by
        rw [hv_eq, hc0, zero_smul]
      rw [← hzero]
      exact hv
    exact hproper (OMA.S_mo_298249.eq_univ_of_zero_mem Γ hopen h0mem)
  · have hneg : - (Finset.univ.centerMass w z) ∈ Γ := by
      rw [hv_eq, ← neg_smul]
      apply horth
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      linarith
    have h0mem : (0 : Fin n → ℝ) ∈ Γ := by
      have hsum := Γ.add_mem hv hneg
      simpa using hsum
    exact hproper (OMA.S_mo_298249.eq_univ_of_zero_mem Γ hopen h0mem)

