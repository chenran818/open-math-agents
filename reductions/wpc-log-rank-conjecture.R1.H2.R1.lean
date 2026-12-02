import OMAReductions.R_wpc_log_rank_conjecture_R1

-- Credit: @chenran818
-- Nisan–Wigderson (1995) monochromatic rectangle formulation; see also
-- Gavinsky et al., Equivalent Formulations of the Log-rank Conjecture, Lemma 3.2.
namespace OMA.R_wpc_log_rank_conjecture_R1_H2_R1
open OMA.S_wpc_log_rank_conjecture

/-- The open geometric ingredient: every nonempty Boolean matrix with rank ≤ r
has a constant subrectangle of density at least 2^(-C log₂(r)^k).
The rank cap r permits uniform use on submatrices, even of rank zero or one. -/
def H1 : Prop :=
  ∃ k C : ℕ, 1 ≤ C ∧
    ∀ (r m n : ℕ) (f : Fin m → Fin n → Bool),
      2 ≤ r → 0 < m → 0 < n → (commMatrix f).rank ≤ r →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (b : Bool),
        (∀ i ∈ A, ∀ j ∈ B, f i j = b) ∧
        (m : ℝ)*n ≤ (2 : ℝ)^((C : ℝ)*Real.logb 2 r ^ k) * (A.card : ℝ)*B.card

/-- Nisan–Wigderson's published protocol conversion: if every nonempty
submatrix has a constant rectangle of density ≥ 2^(-L), its deterministic
communication complexity is O(L log r + log² r). The rank parameter is
the actual rank; padding L to at least one is harmless. -/
def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧
    ∀ (m n : ℕ) (f : Fin m → Fin n → Bool) (L : ℝ),
      2 ≤ (commMatrix f).rank → 1 ≤ L →
      (∀ (m' n' : ℕ) (u : Fin m' → Fin m) (v : Fin n' → Fin n),
         0 < m' → 0 < n' → Function.Injective u → Function.Injective v →
         ∃ (A : Finset (Fin m')) (B : Finset (Fin n')) (b : Bool),
           (∀ i ∈ A, ∀ j ∈ B, f (u i) (v j) = b) ∧
           (m' : ℝ)*n' ≤ (2 : ℝ)^L * (A.card : ℝ)*B.card) →
      (commComplexity f : ℝ) ≤ (K : ℝ) *
        (L * Real.logb 2 (commMatrix f).rank + Real.logb 2 (commMatrix f).rank ^ 2)

theorem main : H1 → H2 → OMA.R_wpc_log_rank_conjecture_R1.H2 := by
  rintro ⟨k,C,hC,h_rect⟩ ⟨K,hK,h_protocol⟩
  refine ⟨k+2,K*(C+1),by exact Nat.mul_pos (by omega) (by omega),?_⟩
  intro m n f hr
  let r := (commMatrix f).rank
  let x : ℝ := Real.logb 2 r
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hx : 1 ≤ x := by
    have h := (Real.logb_le_logb (b:=2) (by norm_num) (by norm_num : 0 < (2 : ℝ))
      (by linarith : 0 < (r : ℝ))).mpr hr'
    simpa [x] using h
  have hC' : 1 ≤ (C : ℝ) := by exact_mod_cast hC
  let L : ℝ := (C : ℝ)*x^k
  have hxk : 1 ≤ x^k := one_le_pow₀ hx
  have hL : 1 ≤ L := by
    dsimp [L]
    nlinarith only [hC',hxk,mul_nonneg (sub_nonneg.mpr hC') (sub_nonneg.mpr hxk)]
  have h := h_protocol m n f L hr hL (by
    intro m' n' u v hm hn hu hv
    have hs : (commMatrix (fun i j => f (u i) (v j))).rank ≤ r :=
      Matrix.rank_submatrix_le (commMatrix f) u v
    exact h_rect r m' n' (fun i j => f (u i) (v j)) hr hm hn hs)
  change (commComplexity f : ℝ) ≤ (K : ℝ)*(L*x+x^2) at h
  change (commComplexity f : ℝ) ≤ ((K*(C+1) : ℕ) : ℝ)*x^(k+2)
  have hx0 : 0 ≤ x := by linarith
  have hp : x^(k+1) ≤ x^(k+2) := pow_le_pow_right₀ hx (by omega)
  have hq : x^2 ≤ x^(k+2) := pow_le_pow_right₀ hx (by omega)
  have hh : L*x ≤ (C : ℝ)*x^(k+2) := by
    dsimp [L]
    rw [mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  calc
    (commComplexity f : ℝ) ≤ (K : ℝ)*(L*x+x^2) := h
    _ ≤ (K : ℝ)*((C : ℝ)*x^(k+2)+x^(k+2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hh hq) (by positivity)
    _ = ((K*(C+1) : ℕ) : ℝ)*x^(k+2) := by push_cast; ring

end OMA.R_wpc_log_rank_conjecture_R1_H2_R1
