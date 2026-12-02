import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1

-- Credit: @chenran818
namespace OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1_H2_R1

open SimpleGraph BigOperators

/-- The remaining local-global problem for the canonical complete rooted
q-ary trees. The vertices are the usual breadth-first heap indices.
The local hypothesis now involves just one explicit ball per vertex. -/
def H1 : Prop :=
  ∀ q h : ℕ, 2 ≤ q → 1 ≤ h →
    let N := ∑ j ∈ Finset.range (h+1), q^j
    let T := SimpleGraph.fromRel
      (fun i j : Fin N => i.val < j.val ∧ (j.val-1)/q = i.val)
    ∀ d : ℕ, ∃ m : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → ¬ T.IsIndContained G →
      (∀ v : V, (G.induce {w | w = v ∨ G.Adj v w ∨ ∃ u, G.Adj v u ∧ G.Adj u w}).Colorable d) →
      G.Colorable m

/-- The elementary universality lemma: every finite tree is an induced
subtree of a complete rooted q-ary tree, by rooting and assigning child
indices recursively. -/
def H2 : Prop :=
  ∀ {W : Type} [Fintype W] (T : SimpleGraph W), T.IsTree →
    ∃ q h : ℕ, 2 ≤ q ∧ 1 ≤ h ∧
      let N := ∑ j ∈ Finset.range (h+1), q^j
      T.IsIndContained (SimpleGraph.fromRel
        (fun i j : Fin N => i.val < j.val ∧ (j.val-1)/q = i.val))

private theorem ball_color {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (hlocal : ∀ {U : Type} [Fintype U] (B : SimpleGraph U), B.IsIndContained G →
      B.Connected → (∃ c : U, ∀ w : U, B.dist c w ≤ 2) → B.Colorable d)
    (v : V) :
    (G.induce {w | w = v ∨ G.Adj v w ∨ ∃ u, G.Adj v u ∧ G.Adj u w}).Colorable d := by
  classical
  let S : Set V := {w | w = v ∨ G.Adj v w ∨ ∃ u, G.Adj v u ∧ G.Adj u w}
  let B := G.induce S
  let c : S := ⟨v, Or.inl rfl⟩
  letI : Fintype S := Fintype.ofFinite S
  have short : ∀ w : S, ∃ p : B.Walk c w, p.length ≤ 2 := by
    intro w
    rcases w with ⟨w,hw⟩
    rcases hw with rfl | ha | ⟨u,hvu,huw⟩
    · exact ⟨Walk.nil,by simp⟩
    · have ha' : B.Adj c ⟨w,Or.inr (Or.inl ha)⟩ := ha
      exact ⟨Walk.cons ha' Walk.nil,by simp⟩
    · let u' : S := ⟨u,Or.inr (Or.inl hvu)⟩
      have ha' : B.Adj c u' := hvu
      have hb' : B.Adj u' ⟨w,Or.inr (Or.inr ⟨u,hvu,huw⟩)⟩ := huw
      exact ⟨Walk.cons ha' (Walk.cons hb' Walk.nil),by simp⟩
  haveI : Nonempty S := ⟨c⟩
  have conn : B.Connected := ⟨by
    intro x y
    obtain ⟨px,_⟩ := short x
    obtain ⟨py,_⟩ := short y
    exact px.reachable.symm.trans py.reachable⟩
  apply hlocal B ⟨SimpleGraph.Embedding.induce S⟩ conn
  refine ⟨c,?_⟩
  intro w
  obtain ⟨p,hp⟩ := short w
  exact (B.dist_le p).trans hp

theorem main : H1 → H2 →
    OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1.H2 := by
  intro h_regular h_embed W _ _ T _ htree _ _ d
  obtain ⟨q,h,hq,hh,hemb⟩ := h_embed T htree
  obtain ⟨m,hm⟩ := h_regular q h hq hh d
  refine ⟨m,?_⟩
  intro V _ G hconn hfree hlocal
  apply hm G hconn
  · intro hc
    exact hfree (hemb.trans hc)
  · exact ball_color G d hlocal

end OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1_H2_R1
