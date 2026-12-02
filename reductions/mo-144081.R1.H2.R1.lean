import OMAReductions.R_mo_144081_R1

-- Credit: @chenran818
namespace OMA.R_mo_144081_R1_H2_R1
open OMA.S_mo_144081 SimpleGraph Finset
open Classical

/-- A deletion-minimal auxiliary set is small: count all degrees using
the tree handshake identity, with auxiliary degree at least three. -/
private theorem cardinal_bound (P Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : 7 ≤ P.card) (hsub : P ⊆ Q) (T : SimpleGraph Q) (hT : T.IsTree)
    (hdeg : ∀ x : Q, (x : EuclideanSpace ℝ (Fin 2)) ∉ P → 3 ≤ T.degree x) :
    Q.card ≤ 2*P.card-2 := by
  classical
  have hcard : P.card ≤ Q.card := Finset.card_le_card hsub
  have hcardQ : 1 < Fintype.card Q := by rw [Fintype.card_coe]; omega
  letI : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp hcardQ
  have hpos (x : Q) : 1 ≤ T.degree x := by
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨p⟩ := hT.connected x y
    cases p with
    | nil => exact (hy rfl).elim
    | cons h p =>
      exact (T.degree_pos_iff_exists_adj x).mpr ⟨_,h⟩
  let A : Finset Q := univ.filter fun x => (x : EuclideanSpace ℝ (Fin 2)) ∈ P
  let B : Finset Q := univ.filter fun x => (x : EuclideanSpace ℝ (Fin 2)) ∉ P
  have hA : A.card ≤ P.card := by
    apply Finset.card_le_card_of_injOn (fun x : Q => (x : EuclideanSpace ℝ (Fin 2)))
    · intro x hx
      change x ∈ A at hx
      exact (mem_filter.mp hx).2
    · exact Subtype.val_injective.injOn
  have hAB : A.card+B.card = Q.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset Q))
      (fun x => (x : EuclideanSpace ℝ (Fin 2)) ∈ P)
    simpa only [A,B,card_univ,Fintype.card_coe] using h
  have hsumA : A.card ≤ ∑ x ∈ A, T.degree x := by
    simpa using (sum_le_sum (s:=A) (f:=fun _ => 1) (g:=fun x => T.degree x) (fun x _ => hpos x))
  have hsumB : 3*B.card ≤ ∑ x ∈ B, T.degree x := by
    have h := sum_le_sum (s:=B) (f:=fun _ => 3) (g:=fun x => T.degree x)
      (fun x hx => hdeg x (mem_filter.mp hx).2)
    simpa [Nat.mul_comm] using h
  have hsum := sum_filter_add_sum_filter_not (univ : Finset Q)
    (fun x => (x : EuclideanSpace ℝ (Fin 2)) ∈ P) (fun x => T.degree x)
  change (∑ x ∈ A, T.degree x)+(∑ x ∈ B, T.degree x) = ∑ x, T.degree x at hsum
  have hh := T.sum_degrees_eq_twice_card_edges
  have he := hT.card_edgeFinset
  rw [Fintype.card_coe] at he
  omega

/-- The sharp ratio remains to be proved only for deletion-minimal integer
witnesses with at most as many extra points as terminals minus two. -/
def H1 : Prop :=
  ∀ P Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q → 7 ≤ P.card →
    (∀ x ∈ Q, ∀ i : Fin 2, ∃ z : ℤ, x i = (z : ℝ)) →
    (∀ x ∈ Q, x ∉ P → mstLength Q < mstLength (Q.erase x)) →
    Q.card ≤ 2*P.card-2 →
    Real.sqrt 3 / 2 * mstLength P ≤ mstLength Q

/-- Metric surgery: removing a vertex of degree at most two in an attained
minimum spanning tree cannot increase its optimum length. For a leaf,
remove the single incident edge; for degree two, replace the two incident
edges by the direct edge, using the triangle inequality. -/
def H2 : Prop :=
  ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), 3 ≤ Q.card →
    ∀ T : SimpleGraph Q, ∀ [DecidableRel T.Adj], T.IsTree →
      mstLength Q = ∑ e ∈ T.edgeFinset,
        Sym2.lift ⟨(dist : Q → Q → ℝ), dist_comm⟩ e →
      ∀ x : Q, T.degree x ≤ 2 → mstLength (Q.erase (x : EuclideanSpace ℝ (Fin 2))) ≤ mstLength Q

theorem main : H1 → H2 → OMA.R_mo_144081_R1.H2 := by
  intro hbound hsurgery P Q hsub hP hgrid hmin
  classical
  have hPQ := Finset.card_le_card hsub
  have hQ : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨T,hT,hcost⟩ := OMA.R_mo_144081_R1.mstLength_attained_by_tree Q hQ
  have hdeg (x : Q) (hx : (x : EuclideanSpace ℝ (Fin 2)) ∉ P) : 3 ≤ T.degree x := by
    by_contra! h
    have hle := hsurgery Q (by omega) T hT hcost x (by omega)
    exact (not_lt_of_ge hle) (hmin x x.property hx)
  exact hbound P Q hsub hP hgrid hmin (cardinal_bound P Q hP hsub T hT hdeg)

end OMA.R_mo_144081_R1_H2_R1
