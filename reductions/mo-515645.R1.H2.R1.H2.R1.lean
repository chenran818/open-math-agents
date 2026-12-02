import OMAReductions.R_mo_515645_R1_H2_R1

/-! Separate electrical solvability from the strain bound. -/
namespace OMA.R_mo_515645_R1_H2_R1_H2_R1
open Finset Matrix
open scoped Classical
open OMA.R_mo_515645_R1

private theorem symmetric_range {T : Type} [Fintype T] (A : Matrix T T ℚ)
    (hA : A.IsSymm) (r : T → ℚ)
    (hr : ∀ z : T → ℚ, A *ᵥ z = 0 → ∑ t, z t * r t = 0) :
    ∃ q : T → ℚ, A *ᵥ q = r := by
  classical
  let f := A.mulVecLin
  change ∃ q, f q = r
  apply LinearMap.mem_range.mp
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff f.range r).mp
  intro φ hφ
  let z (t : T) := φ (Pi.single t 1)
  have hform (u : T → ℚ) : φ u = ∑ t, z t * u t := by
    have hu : u = ∑ t : T, u t • Pi.single t (1 : ℚ) := by
      ext i
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        Finset.sum_ite_eq', eq_comm]
    calc
      φ u = φ (∑ t : T, u t • Pi.single t (1 : ℚ)) := congrArg φ hu
      _ = ∑ t, z t * u t := by simp [map_sum, LinearMap.map_smul, z, smul_eq_mul, mul_comm]
  have hk : A *ᵥ z = 0 := by
    ext t
    have hmem : A *ᵥ Pi.single t 1 ∈ f.range := ⟨Pi.single t 1,rfl⟩
    have hzero := (Submodule.mem_dualAnnihilator φ).mp hφ _ hmem
    rw [Matrix.mulVec_single_one,hform] at hzero
    change ∑ j, A t j * z j = 0
    calc
      _ = ∑ j, z j * A j t := sum_congr rfl fun j _ => by rw [hA.apply t j,mul_comm]
      _ = 0 := hzero
  rw [hform]
  exact hr z hk

/-- Rational solvability under the mass compatibility condition, formulated
as a sum against functions constant on the support of each row. -/
private theorem solve_balance {S T : Type} [Fintype S] [Fintype T]
    (w : S → ℚ) (c : S → T → ℚ)
    (hcn : ∀ s t, 0 ≤ c s t)
    (hrow : ∀ s, ∑ t, c s t = w s)
    (r : T → ℚ)
    (hcompat : ∀ z : T → ℚ, (∀ s t u, 0 < c s t → 0 < c s u → z t = z u) →
      ∑ t, z t * r t = 0) :
    ∃ q : T → ℚ, ∀ t, (∑ s, c s t * (q t - (∑ u, c s u * q u)/w s)) = r t := by
  classical
  let L (t : T) := ∑ s, c s t
  let m (q : T → ℚ) (s : S) := (∑ t, c s t*q t)/w s
  let A : Matrix T T ℚ := Matrix.of fun t u =>
    (if t=u then L t else 0) - ∑ s, (c s t*c s u)/w s
  have hsymm : A.IsSymm := by
    ext i j
    change (if j=i then L j else 0) - ∑ s, c s j*c s i/w s =
      (if i=j then L i else 0) - ∑ s, c s i*c s j/w s
    by_cases h : j=i
    · subst j; rfl
    · simp [h,Ne.symm h,mul_comm]
  have happly (q : T → ℚ) (t : T) :
      (A *ᵥ q) t = ∑ s, c s t * (q t-m q s) := by
    change (∑ u, ((if t=u then L t else 0) - ∑ s, c s t*c s u/w s)*q u) = _
    simp only [sub_mul,sum_sub_distrib]
    have hdiag : (∑ u, (if t=u then L t else 0)*q u) = L t*q t := by
      simp [ite_mul,Finset.sum_ite_eq,eq_comm]
    rw [hdiag]
    have hrest : (∑ u, (∑ s, c s t*c s u/w s)*q u) = ∑ s, c s t*m q s := by
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      dsimp [m]
      rw [div_eq_mul_inv,mul_left_comm, sum_mul] -- expose the sum
      apply sum_congr rfl
      intro u _
      ring
    rw [hrest]
    simp [L,mul_sub,sum_sub_distrib,sum_mul]
  have hmean (q : T → ℚ) (s : S) : w s*m q s = ∑ t, c s t*q t := by
    by_cases hz : w s = 0
    · have hzero : ∀ t, c s t = 0 := by
        have hh : ∑ t, c s t = 0 := (hrow s).trans hz
        exact fun t => (sum_eq_zero_iff_of_nonneg (fun j _ => hcn s j)).mp hh t (mem_univ _)
      simp [hz,m,hzero]
    · dsimp [m]
      field_simp
  have hkernel (z : T → ℚ) (hz : A *ᵥ z = 0) :
      ∀ s t u, 0 < c s t → 0 < c s u → z t = z u := by
    have hcent (s : S) : ∑ t, c s t*(z t-m z s) = 0 := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hrow,hmean,sub_self]
    have hvar (s : S) :
        (∑ t, c s t*(z t-m z s)^2) = ∑ t, c s t*(z t-m z s)*z t := by
      calc
        _ = (∑ t, c s t*(z t-m z s)*z t) - m z s*(∑ t, c s t*(z t-m z s)) := by
          rw [mul_sum,← sum_sub_distrib]
          apply sum_congr rfl
          intro t _
          ring
        _ = _ := by rw [hcent]; ring
    have hcol (t : T) : ∑ s, c s t*(z t-m z s) = 0 := by
      rw [← happly, hz]
      rfl
    have htotal : (∑ s, ∑ t, c s t*(z t-m z s)^2) = 0 := calc
      _ = ∑ s, ∑ t, c s t*(z t-m z s)*z t := sum_congr rfl fun s _ => hvar s
      _ = ∑ t, (∑ s, c s t*(z t-m z s))*z t := by rw [sum_comm]; simp [sum_mul]
      _ = 0 := by simp [hcol]
    have hs0 (s : S) : ∑ t, c s t*(z t-m z s)^2 = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun s _ => sum_nonneg fun t _ => mul_nonneg (hcn s t) (sq_nonneg _))).mp
        htotal s (mem_univ _)
    have hequal (s : S) (t : T) (hp : 0 < c s t) : z t = m z s := by
      have hzero := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hcn s j) (sq_nonneg _))).mp
        (hs0 s) t (mem_univ _)
      have hsq := (mul_eq_zero.mp hzero).resolve_left hp.ne'
      exact sub_eq_zero.mp (by simpa [pow_two] using hsq)
    intro s t u ht hu
    exact (hequal s t ht).trans (hequal s u hu).symm
  obtain ⟨q,hq⟩ := symmetric_range A hsymm r (fun z hz => hcompat z (hkernel z hz))
  exact ⟨q,fun t => (happly q t).symm.trans (congrFun hq t)⟩

/-- Component-wise compatibility of the capped target. No electrical unknowns. -/
def H1 : Prop :=
  ∀ (n k : ℕ), k < n →
    (k + 1).factorial * Nat.stirlingSecond n (k + 1) ≤ k.factorial * Nat.stirlingSecond n k →
    11 * k + 2 < 8 * n → 35 ≤ n →
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := b
  let v := a
  let E := fun t s => joins s t
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin k → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∀ z : (Fin k → Fin (n + 1)) → ℚ,
    (∀ s t u, E s t → E s u → z t = z u) →
    ∑ t, z t * (L t - min (v t) (μ * L t)) = 0

/-- Genuine remaining edge-strain estimate on a solution of the linear balance equations. -/
def H2 : Prop :=
  ∀ (n k : ℕ), k < n →
    (k + 1).factorial * Nat.stirlingSecond n (k + 1) ≤ k.factorial * Nat.stirlingSecond n k →
    11 * k + 2 < 8 * n → 35 ≤ n →
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := b
  let v := a
  let E := fun t s => joins s t
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin k → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∀ (μ : ℚ), 1 ≤ μ → ∀ q : (Fin k → Fin (n + 1)) → ℚ,
    (∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t)) →
    ∀ s t, E s t → q t ≤ 1 + m q s

theorem main : H1 → H2 → OMA.R_mo_515645_R1_H2_R1.H2 := by
  intro hmass hstrain n k hk hsize hlow hn
  let aFormula (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let bFormula (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joinFormula (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < aFormula s ∧ 0 < bFormula t ∧ ∃ g : Fin (k + 1) → Fin k,
      Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := bFormula
  let v := aFormula
  let E := fun t s => joinFormula s t
  let denom (s : Fin (k+1) → Fin (n+1)) := ∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0
  let c (s : Fin (k+1) → Fin (n+1)) (t : Fin k → Fin (n+1)) :=
    @ite ℚ (E s t) (Classical.propDecidable _) (w s*v t/denom s) 0
  let L (t : Fin k → Fin (n+1)) := ∑ s, c s t
  let m (q : (Fin k → Fin (n+1)) → ℚ) s := (∑ t, c s t*q t)/w s
  change ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t*(1+m q s-q t) = min (v t) (μ*L t)
  have hkpos : 0 < k := by
    by_contra h
    have hz : k = 0 := by omega
    subst k
    cases n with
    | zero => omega
    | succ n => simp [Nat.stirlingSecond_one_right,Nat.stirlingSecond_succ_zero] at hsize
  have hneighbor : ∀ s, 0 < w s → 0 < denom s := by
    let C := {f : Fin n → Fin k // Function.Surjective f}
    let D := {f : Fin n → Fin (k+1) // Function.Surjective f}
    let x (f : C) (i : Fin k) : Fin (n+1) :=
      ⟨(univ.filter fun a => f.1 a = i).card,Nat.lt_succ_of_le (by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun a => f.1 a = i))⟩
    let y (f : D) (i : Fin (k+1)) : Fin (n+1) :=
      ⟨(univ.filter fun a => f.1 a = i).card,Nat.lt_succ_of_le (by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun a => f.1 a = i))⟩
    let a (s : Fin k → Fin (n+1)) : ℚ := (univ.filter fun f => x f = s).card
    let b (t : Fin (k+1) → Fin (n+1)) : ℚ := (univ.filter fun f => y f = t).card
    have ha : aFormula = a := by
      funext s
      dsimp only [aFormula,a]
      exact congrArg (fun z : ℕ => (z : ℚ)) (bounded_shape_weight n k s).symm
    have hb : bFormula = b := by
      funext t
      dsimp only [bFormula,b]
      exact congrArg (fun z : ℕ => (z : ℚ)) (bounded_shape_weight n (k+1) t).symm
    simpa only [w,v,E,denom,joinFormula,ha,hb] using (shape_neighbors n k hk).2 hkpos
  have hv : ∀ t, 0 ≤ v t := fun t => Nat.cast_nonneg _
  have hw : ∀ s, 0 ≤ w s := fun s => Nat.cast_nonneg _
  have hcn (s t) : 0 ≤ c s t := by
    dsimp [c]
    split
    · apply div_nonneg (mul_nonneg (hw s) (hv t))
      apply sum_nonneg
      intro u _
      split <;> simp [hv]
    · simp
  have hrow (s) : ∑ t, c s t = w s := by
    by_cases hz : w s = 0
    · simp [c,hz]
    have hd := hneighbor s (lt_of_le_of_ne (hw s) (Ne.symm hz))
    calc
      _ = ∑ t, (w s/denom s) * (@ite ℚ (E s t) (Classical.propDecidable _) (v t) 0) := by
        apply sum_congr rfl
        intro t _
        by_cases he : E s t
        · simp [c,he,div_mul_eq_mul_div]
        · simp [c,he]
      _ = w s := by
        rw [← mul_sum]
        change w s/denom s*denom s = w s
        exact div_mul_cancel₀ _ hd.ne'
  obtain ⟨μ,hμ,hcompat⟩ := hmass n k hk hsize hlow hn
  have hcomp : ∀ z : (Fin k → Fin (n+1)) → ℚ,
      (∀ s t u, 0 < c s t → 0 < c s u → z t=z u) →
      ∑ t, z t*(L t-min (v t) (μ*L t)) = 0 := by
    intro z hz
    apply hcompat z
    intro s t u ht hu
    apply hz s t u
    · have h1 : 0 < w s := ht.2.1
      have h2 : 0 < v t := ht.1
      dsimp only [c]
      rw [if_pos ht]
      exact div_pos (mul_pos h1 h2) (hneighbor s h1)
    · have h1 : 0 < w s := hu.2.1
      have h2 : 0 < v u := hu.1
      dsimp only [c]
      rw [if_pos hu]
      exact div_pos (mul_pos h1 h2) (hneighbor s h1)
  obtain ⟨q,hq⟩ := solve_balance w c hcn hrow _ hcomp
  have hbalance (t) : ∑ s, c s t*(1+m q s-q t) = min (v t) (μ*L t) := by
    have hqt := hq t
    change (∑ s, c s t*(q t-m q s)) = L t-min (v t) (μ*L t) at hqt
    calc
      _ = ∑ s, c s t*(1-(q t-m q s)) := sum_congr rfl fun s _ => by ring
      _ = L t-(∑ s, c s t*(q t-m q s)) := by simp [L,mul_sub,sum_sub_distrib]
      _ = _ := by rw [hqt]; ring
  refine ⟨μ,hμ,q,?_ ,hbalance⟩
  exact hstrain n k hk hsize hlow hn μ hμ q hbalance

end OMA.R_mo_515645_R1_H2_R1_H2_R1
