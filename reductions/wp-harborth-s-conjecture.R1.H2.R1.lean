import OMAReductions.R_wp_harborth_s_conjecture_R1

/-!
# Low-degree insertion reduction for Harborth
A smallest counterexample among maximal straight-line planar graphs has minimum degree at least four,
provided that deletion preserves maximality for degree at most three and rational low-degree insertion
is available. Separate the combinatorial deletion and geometric insertion steps.
-/
-- Credit: @chenran818
-- uses note #851803

namespace OMA.R_wp_harborth_s_conjecture_R1_H2_R1

open OMA.S_wp_harborth_s_conjecture

private theorem restrict_plane {V : Type} (G : SimpleGraph V) {v : V}
    {pos : V → Plane} (h : IsPlaneStraightLineDrawing G pos) :
    IsPlaneStraightLineDrawing (G.induce {w | w ≠ v})
      (fun w => pos w.val) := by
  obtain ⟨hi,hv,he⟩ := h
  refine ⟨hi.comp Subtype.val_injective, ?_, ?_⟩
  · intro a b hab c
    exact hv a.val b.val hab c.val
  · intro a b c d hab hcd hne
    apply he a.val b.val c.val d.val hab hcd
    intro h
    apply hne
    exact Sym2.map.injective (f := Subtype.val) Subtype.val_injective h

/-- The planar combinatorics of deleting a vertex of degree at most three. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    (∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos) →
    (∀ H : SimpleGraph V, G ≤ H →
      (∃ pos : V → Plane, IsPlaneStraightLineDrawing H pos) → H = G) →
    ∀ v : V, (G.neighborSet v).ncard ≤ 3 →
      ∀ H : SimpleGraph {w : V // w ≠ v}, G.induce {w | w ≠ v} ≤ H →
        (∃ pos : {w : V // w ≠ v} → Plane, IsPlaneStraightLineDrawing H pos) →
        H = G.induce {w | w ≠ v}

/-- Low-degree insertion. For degree three in a triangulation, the neighbors form a face
after deletion, and the local rational-distance theorem for a triangle gives an insertion. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    (∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos) →
    (∀ H : SimpleGraph V, G ≤ H →
      (∃ pos : V → Plane, IsPlaneStraightLineDrawing H pos) → H = G) →
    ∀ v : V, (G.neighborSet v).ncard ≤ 3 →
      (∃ pos : {w : V // w ≠ v} → Plane,
        IsPlaneStraightLineDrawing (G.induce {w | w ≠ v}) pos ∧
        ∀ a b, (G.induce {w | w ≠ v}).Adj a b →
          ∃ q : ℚ, dist (pos a) (pos b) = (q : ℝ)) →
      ∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos ∧
        ∀ a b, G.Adj a b → ∃ q : ℚ, dist (pos a) (pos b) = (q : ℝ)

/-- The residual case has no low-degree insertion vertex. -/
def H3 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    (∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos) →
    (∀ H : SimpleGraph V, G ≤ H →
      (∃ pos : V → Plane, IsPlaneStraightLineDrawing H pos) → H = G) →
    (∀ v : V, 4 ≤ (G.neighborSet v).ncard) →
    ∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos ∧
      ∀ a b, G.Adj a b → ∃ q : ℚ, dist (pos a) (pos b) = (q : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_wp_harborth_s_conjecture_R1.H2 := by
  intro h1 h2 h3
  classical
  have aux : ∀ (n : ℕ) (V : Type) [Finite V] (G : SimpleGraph V),
      Nat.card V = n →
      (∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos) →
      (∀ H : SimpleGraph V, G ≤ H →
        (∃ pos : V → Plane, IsPlaneStraightLineDrawing H pos) → H = G) →
      ∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos ∧
        ∀ a b, G.Adj a b → ∃ q : ℚ, dist (pos a) (pos b) = (q : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ G hn hG hmax
      by_cases hlow : ∃ v, (G.neighborSet v).ncard ≤ 3
      · obtain ⟨v,hv⟩ := hlow
        let W := {w : V // w ≠ v}
        let K := G.induce {w | w ≠ v}
        letI := Fintype.ofFinite V
        letI := Fintype.ofFinite W
        have hc : Nat.card W < n := by
          rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_subtype_lt (x := v) (p := fun w => w ≠ v) (not_not_intro rfl)
        have hdraw : ∃ pos : W → Plane, IsPlaneStraightLineDrawing K pos := by
          obtain ⟨pos,hpos⟩ := hG
          exact ⟨_,restrict_plane G hpos⟩
        exact h2 V G hG hmax v hv
          (ih (Nat.card W) hc W K rfl hdraw (h1 V G hG hmax v hv))
      · apply h3 V G hG hmax
        intro v
        by_contra! hv
        exact hlow ⟨v,by omega⟩
  intro V _ G hG hmax
  exact aux (Nat.card V) V G rfl hG hmax

end OMA.R_wp_harborth_s_conjecture_R1_H2_R1
