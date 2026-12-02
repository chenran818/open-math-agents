import OMAReductions.R_opg_4_flow_conjecture_R2

-- Credit: @chenran818
/-!
# Even subgraph cover plus Eulerian orientation

Separate the graph-minor part, producing two subsets of edges with even
degree at every vertex and covering all the edges, from the orientation
lemma for a single even subgraph. Loops contribute twice to the degree.
If the two signed unit flows are x,y, then x+2y is a balanced integer
flow; its magnitude is in {1,2,3} on every covered edge.
-/

namespace OMA.R_opg_4_flow_conjecture_R2_H2_R1

open OMA.S_opg_4_flow_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (tail head : E → V),
    Bridgeless tail head → ¬ HasMinor tail head petersen →
    ¬ (∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : E, e ∉ S ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)))
        u w) →
    ∃ A B : Finset E, A ∪ B = Finset.univ ∧
      (∀ v : V, Even ((A.filter (fun e => tail e = v)).card + (A.filter (fun e => head e = v)).card)) ∧
      (∀ v : V, Even ((B.filter (fun e => tail e = v)).card + (B.filter (fun e => head e = v)).card))

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (A : Finset E),
    (∀ v : V, Even ((A.filter (fun e => tail e = v)).card + (A.filter (fun e => head e = v)).card)) →
    ∃ f : E → ℤ, (∀ e ∈ A, f e = -1 ∨ f e = 1) ∧ (∀ e ∉ A, f e = 0) ∧
      ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
        ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e

theorem main : H1 → H2 → OMA.R_opg_4_flow_conjecture_R2.H2 := by
  intro h1 h2 V E _ _ _ tail head hbridge hminor hcut
  letI : DecidableEq E := Classical.decEq E
  obtain ⟨A, B, hcover, ha, hb⟩ := h1 V E tail head hbridge hminor hcut
  obtain ⟨a, hap, haz, hac⟩ := h2 V E tail head A ha
  obtain ⟨b, hbp, hbz, hbc⟩ := h2 V E tail head B hb
  refine ⟨fun e => a e + 2*b e, ?_, ?_⟩
  · intro e
    have hx : a e = -1 ∨ a e = 0 ∨ a e = 1 := by
      by_cases he : e ∈ A
      · rcases hap e he with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (haz e he))
    have hy : b e = -1 ∨ b e = 0 ∨ b e = 1 := by
      by_cases he : e ∈ B
      · rcases hbp e he with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (hbz e he))
    have hh : a e ≠ 0 ∨ b e ≠ 0 := by
      have he : e ∈ A ∪ B := by simp [hcover]
      rcases Finset.mem_union.mp he with h | h
      · left
        rcases hap e h with he | he <;> simp [he]
      · right
        rcases hbp e h with he | he <;> simp [he]
    rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> simp_all
  · intro v
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hac v, hbc v]

end OMA.R_opg_4_flow_conjecture_R2_H2_R1
