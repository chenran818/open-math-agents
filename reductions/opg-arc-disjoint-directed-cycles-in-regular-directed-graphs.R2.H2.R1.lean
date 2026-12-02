import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2
import Mathlib

/-!
Suppress any vertex whose incoming and outgoing neighborhoods have a
bijection of compatible pairs: a compatible pair has distinct endpoints
and is not already joined by an arc in the relevant direction.
Replacing u→x→v by u→v preserves simplicity and exact indegree and
outdegree, with one fewer vertex. A packed cycle in the compressed graph
lifts to a nonempty relation closed under successors; selecting a cycle
in that relation handles repeated visits to x without requiring the
expanded walk itself to be simple. Different compressed arcs have
disjoint expansions, since the pairing is a bijection.

Consequently it suffices to consider graphs with no suppressible vertex.
Hall's theorem gives, at every x, two neighbor subsets A and B with
|A|+|B|>k, and every pair a∈A,b∈B either equal or joined by a→b.
For oriented graphs equality is impossible; these are complete directed
bipartite subgraphs around every vertex, with both sides strictly smaller
than k. The second case contains a reciprocal pair. Degree two is eliminated
unconditionally: the strict Hall defect is impossible in the oriented case;
in the reciprocal case, delete a 2-cycle and two cycles of the balanced
residual graph. The original neighbors guarantee an arc after two deletions. The fully
symmetric case is also discharged using @Oceanswave’s handshaking proof. This is distinct from merely excluding symmetric graphs.
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R1
open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open Finset Function
open scoped Classical

lemma cycle_of_closed_relation {V : Type} [Fintype V] (G : Digraph V) (R : V→V→Prop)
    (hsub : ∀ u v,R u v→G.Adj u v) (hl : ∀ u,¬G.Adj u u)
    (h₀ : ∃ u v,R u v) (hnext : ∀ u v,R u v→∃ w,R v w) :
    ∃ m : ℕ, ∃ c : Fin m→V, IsDirectedCycle G c ∧ ∀ e∈arcSet c,R e.1 e.2 := by
  classical
  let W := {v : V // ∃ w,R v w}
  obtain ⟨u,v,huv⟩ := h₀
  let a : W := ⟨u,v,huv⟩
  have hsucc (z : W) : ∃ y : W,R z.val y.val := by
    obtain ⟨w,hw⟩ := z.property
    exact ⟨⟨w,hnext z.val w hw⟩,hw⟩
  choose f hf using hsucc
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] a)
  have hper : ∃ z : W,z∈periodicPts f := by
    rcases lt_or_gt_of_ne hij with h|h
    · refine ⟨f^[i] a,mem_periodicPts.mpr ⟨j-i,by omega,?_⟩⟩
      change f^[j-i] (f^[i] a)=f^[i] a
      rw [←iterate_add_apply,Nat.sub_add_cancel h.le]
      exact heq.symm
    · refine ⟨f^[j] a,mem_periodicPts.mpr ⟨i-j,by omega,?_⟩⟩
      change f^[i-j] (f^[j] a)=f^[j] a
      rw [←iterate_add_apply,Nat.sub_add_cancel h.le]
      exact heq
  obtain ⟨z,hz⟩ := hper
  let m := minimalPeriod f z
  have hmpos : 0 < m := minimalPeriod_pos_of_mem_periodicPts hz
  have hm2 : 2 ≤ m := by
    by_contra! h
    have hm1 : m=1 := by omega
    have hp : f^[m] z=z := iterate_minimalPeriod
    rw [hm1,Function.iterate_one] at hp
    have ht := hf z
    rw [hp] at ht
    exact hl z.val (hsub _ _ ht)
  letI : NeZero m := ⟨hmpos.ne'⟩
  let c (i : Fin m) : V := (f^[i.val] z).val
  have hinj : Injective c := by
    intro i j h
    apply Fin.ext
    exact iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (Subtype.ext h)
  have hR (i : Fin m) : R (c i) (c (finRotate m i)) := by
    have hrot : (finRotate m i).val = (i.val+1)%m := by
      rw [finRotate_apply,Fin.val_add]
      simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
    dsimp only [c]
    rw [hrot]
    change R (f^[i.val] z).val (f^[(i.val+1)%minimalPeriod f z] z).val
    rw [iterate_mod_minimalPeriod_eq,iterate_succ_apply']
    exact hf _
  refine ⟨m,c,⟨hm2,hinj,fun i=>hsub _ _ (hR i)⟩,?_⟩
  rintro e ⟨i,rfl⟩
  exact hR i


lemma lift_cycle {V : Type} [Fintype V] (G : Digraph V) (x : V)
    (H : Digraph {v : V // v≠x})
    (hl : ∀ u,¬G.Adj u u)
    (hshort : ∀ u v, H.Adj u v → ¬G.Adj u.val v.val → G.Adj u.val x ∧ G.Adj x v.val)
    {m : ℕ} (c : Fin m→{v : V // v≠x}) (hc : IsDirectedCycle H c) :
    ∃ n : ℕ, ∃ d : Fin n→V, IsDirectedCycle G d ∧
      ∀ e∈arcSet d, ∃ u v : {v : V // v≠x}, (u,v)∈arcSet c ∧
        ((G.Adj u.val v.val ∧ e=(u.val,v.val)) ∨
          (¬G.Adj u.val v.val ∧ (e=(u.val,x) ∨ e=(x,v.val)))) := by
  classical
  let a (i : Fin m) := (c i).val
  let b (i : Fin m) := (c (finRotate m i)).val
  let R (u v : V) : Prop := ∃ i : Fin m,
    (G.Adj (a i) (b i) ∧ (u,v)=(a i,b i)) ∨
    (¬G.Adj (a i) (b i) ∧ ((u,v)=(a i,x) ∨ (u,v)=(x,b i)))
  have hf (i : Fin m) : ∃ v,R (a i) v := by
    by_cases h : G.Adj (a i) (b i)
    · exact ⟨b i,i,Or.inl ⟨h,rfl⟩⟩
    · exact ⟨x,i,Or.inr ⟨h,Or.inl rfl⟩⟩
  have hsub (u v : V) (h : R u v) : G.Adj u v := by
    obtain ⟨i,hi⟩ := h
    rcases hi with ⟨hG,he⟩ | ⟨hn,he|he⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hG
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact (hshort _ _ (hc.2.2 i) hn).1
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact (hshort _ _ (hc.2.2 i) hn).2
  have hnext (u v : V) (h : R u v) : ∃ w,R v w := by
    obtain ⟨i,hi⟩ := h
    rcases hi with ⟨hG,he⟩ | ⟨hn,he|he⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hf (finRotate m i)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨b i,i,Or.inr ⟨hn,Or.inr rfl⟩⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hf (finRotate m i)
  have hnon : ∃ u v,R u v := ⟨a ⟨0,by have := hc.1; omega⟩,hf _⟩
  obtain ⟨n,d,hd,hR⟩ := cycle_of_closed_relation G R hsub hl hnon hnext
  refine ⟨n,d,hd,?_⟩
  intro e he
  obtain ⟨i,hi⟩ := hR e he
  exact ⟨c i,c (finRotate m i),⟨i,rfl⟩,hi⟩

lemma arc_adj {V : Type} (G : Digraph V) {n : ℕ} {c : Fin n→V}
    (hc : IsDirectedCycle G c) (e : V×V) (he : e∈arcSet c) : G.Adj e.1 e.2 := by
  obtain ⟨i,rfl⟩ := he
  exact hc.2.2 i

lemma expansion_collision {V : Type} (G : Digraph V) (x : V)
    (H : Digraph {v : V // v≠x})
    (hout : ∀ u v w, H.Adj u v → ¬G.Adj u.val v.val →
        H.Adj u w → ¬G.Adj u.val w.val → v=w)
    (hin : ∀ u v w, H.Adj u w → ¬G.Adj u.val w.val →
        H.Adj v w → ¬G.Adj v.val w.val → u=v)
    (u v u' v' : {v : V // v≠x}) (e : V×V) (ha : H.Adj u v) (hb : H.Adj u' v')
    (h1 : (G.Adj u.val v.val ∧ e=(u.val,v.val)) ∨
        (¬G.Adj u.val v.val ∧ (e=(u.val,x) ∨ e=(x,v.val))))
    (h2 : (G.Adj u'.val v'.val ∧ e=(u'.val,v'.val)) ∨
        (¬G.Adj u'.val v'.val ∧ (e=(u'.val,x) ∨ e=(x,v'.val)))) :
    (u,v)=(u',v') := by
  rcases h1 with ⟨hG,he⟩|⟨hn,he|he⟩ <;> rcases h2 with ⟨hG',he'⟩|⟨hn',he'|he'⟩
  · have h := Prod.mk.inj (he.symm.trans he')
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · exact (v.property (Prod.mk.inj (he.symm.trans he')).2).elim
  · exact (u.property (Prod.mk.inj (he.symm.trans he')).1).elim
  · exact (v'.property (Prod.mk.inj (he.symm.trans he')).2.symm).elim
  · have hu : u=u' := Subtype.ext (Prod.mk.inj (he.symm.trans he')).1
    subst u'
    exact Prod.ext rfl (hout _ _ _ ha hn hb hn')
  · exact (u.property (Prod.mk.inj (he.symm.trans he')).1).elim
  · exact (u'.property (Prod.mk.inj (he.symm.trans he')).1.symm).elim
  · exact (u'.property (Prod.mk.inj (he.symm.trans he')).1.symm).elim
  · have hv : v=v' := Subtype.ext (Prod.mk.inj (he.symm.trans he')).2
    subst v'
    exact Prod.ext (hin _ _ _ ha hn hb hn') rfl

lemma lift_family {V : Type} [Fintype V] (G : Digraph V) (x : V)
    (H : Digraph {v : V // v≠x})
    (hl : ∀ u,¬G.Adj u u)
    (hshort : ∀ u v, H.Adj u v → ¬G.Adj u.val v.val → G.Adj u.val x ∧ G.Adj x v.val)
    (hout : ∀ u v w, H.Adj u v → ¬G.Adj u.val v.val →
        H.Adj u w → ¬G.Adj u.val w.val → v=w)
    (hin : ∀ u v w, H.Adj u w → ¬G.Adj u.val w.val →
        H.Adj v w → ¬G.Adj v.val w.val → u=v)
    (t : ℕ) (len : Fin t→ℕ) (cyc : ∀ j,Fin (len j)→{v : V // v≠x})
    (hc : ∀ j,IsDirectedCycle H (cyc j))
    (hd : ∀ i j,i≠j→Disjoint (arcSet (cyc i)) (arcSet (cyc j))) :
    ∃ (len' : Fin t→ℕ) (cyc' : ∀ j,Fin (len' j)→V),
      (∀ j,IsDirectedCycle G (cyc' j)) ∧
      ∀ i j,i≠j→Disjoint (arcSet (cyc' i)) (arcSet (cyc' j)) := by
  classical
  choose len' c' hc' hsubset using fun j => lift_cycle G x H hl hshort (cyc j) (hc j)
  refine ⟨len',c',hc',?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro e hei hej
  obtain ⟨u,v,huv,he1⟩ := hsubset i e hei
  obtain ⟨u',v',huv',he2⟩ := hsubset j e hej
  have h := expansion_collision G x H hout hin u v u' v' e
    (arc_adj H (hc i) (u,v) huv) (arc_adj H (hc j) (u',v') huv') he1 he2
  exact (Set.disjoint_left.mp (hd i j hij)) huv (h.symm ▸ huv')


lemma replacement_card {V : Type} [Fintype V] [DecidableEq V] (x : V)
    (P : V→Prop) [DecidablePred P] (g : P x → {v : V // v≠x})
    (hg : ∀ h : P x, ¬P (g h).val) :
    (univ.filter P).card =
      (univ.filter (fun v : {v : V // v≠x} => P v.val ∨ ∃ h : P x, v=g h)).card := by
  classical
  refine card_bij (fun a ha => if h : a=x then g (h ▸ (mem_filter.mp ha).2) else ⟨a,h⟩) ?_ ?_ ?_
  · intro a ha
    split_ifs with h
    · exact mem_filter.mpr ⟨mem_univ _,Or.inr ⟨h ▸ (mem_filter.mp ha).2,rfl⟩⟩
    · exact mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp ha).2⟩
  · intro a ha b hb he
    by_cases h1 : a=x <;> by_cases h2 : b=x
    · exact h1.trans h2.symm
    · simp only [dif_pos h1,dif_neg h2] at he
      have hh := hg (h1 ▸ (mem_filter.mp ha).2)
      rw [he] at hh
      exact (hh (mem_filter.mp hb).2).elim
    · simp only [dif_neg h1,dif_pos h2] at he
      have hh := hg (h2 ▸ (mem_filter.mp hb).2)
      rw [←he] at hh
      exact (hh (mem_filter.mp ha).2).elim
    · simp only [dif_neg h1,dif_neg h2] at he
      exact congrArg Subtype.val he
  · intro b hb
    rcases (mem_filter.mp hb).2 with h|⟨h,he⟩
    · refine ⟨b.val,mem_filter.mpr ⟨mem_univ _,h⟩,?_⟩
      simp [b.property]
    · refine ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,?_⟩
      simp [he]

lemma suppress {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hl : ∀ v,¬G.Adj v v)
    (ho : ∀ v,(univ.filter fun w=>G.Adj v w).card=k)
    (hi : ∀ v,(univ.filter fun w=>G.Adj w v).card=k)
    (x : V) (f : {u : V // G.Adj u x} ≃ {v : V // G.Adj x v})
    (hf : ∀ u, u.val≠(f u).val ∧ ¬G.Adj u.val (f u).val)
    (step : ∀ (H : Digraph {v : V // v≠x}) [DecidableRel H.Adj],
      (∀ v,¬H.Adj v v) →
      (∀ v,(univ.filter fun w=>H.Adj v w).card=k) →
      (∀ v,(univ.filter fun w=>H.Adj w v).card=k) →
      ∃ (len : Fin ((k+1).choose 2)→ℕ) (cyc : ∀ j,Fin (len j)→{v : V // v≠x}),
        (∀ j,IsDirectedCycle H (cyc j)) ∧
        ∀ i j,i≠j→Disjoint (arcSet (cyc i)) (arcSet (cyc j))) :
    ∃ (len : Fin ((k+1).choose 2)→ℕ) (cyc : ∀ j,Fin (len j)→V),
      (∀ j,IsDirectedCycle G (cyc j)) ∧
      ∀ i j,i≠j→Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  classical
  let W := {v : V // v≠x}
  let H : Digraph W := ⟨fun u v=>G.Adj u.val v.val ∨
    ∃ a : {w : V // G.Adj w x}, a.val=u.val ∧ (f a).val=v.val⟩
  have hxout (v : {v : V // G.Adj x v}) : v.val≠x := by
    intro h
    have hv := v.property
    rw [h] at hv
    exact hl x hv
  have hxin (u : {u : V // G.Adj u x}) : u.val≠x := by
    intro h
    have hu := u.property
    rw [h] at hu
    exact hl x hu
  have hHl (u : W) : ¬H.Adj u u := by
    rintro (hg|⟨a,ha,hfa⟩)
    · exact hl _ hg
    · exact (hf a).1 (ha.trans hfa.symm)
  have hshort (u v : W) (h : H.Adj u v) (hn : ¬G.Adj u.val v.val) :
      G.Adj u.val x ∧ G.Adj x v.val := by
    rcases h with hg|⟨a,ha,hfa⟩
    · exact (hn hg).elim
    · exact ⟨ha ▸ a.property,hfa ▸ (f a).property⟩
  have hout (u v w : W) (h1 : H.Adj u v) (hn1 : ¬G.Adj u.val v.val)
      (h2 : H.Adj u w) (hn2 : ¬G.Adj u.val w.val) : v=w := by
    rcases h1 with hg|⟨a,ha,hva⟩
    · exact (hn1 hg).elim
    rcases h2 with hg|⟨b,hb,hwb⟩
    · exact (hn2 hg).elim
    have he : a=b := Subtype.ext (ha.trans hb.symm)
    subst b
    exact Subtype.ext (hva.symm.trans hwb)
  have hin (u v w : W) (h1 : H.Adj u w) (hn1 : ¬G.Adj u.val w.val)
      (h2 : H.Adj v w) (hn2 : ¬G.Adj v.val w.val) : u=v := by
    rcases h1 with hg|⟨a,ha,hwa⟩
    · exact (hn1 hg).elim
    rcases h2 with hg|⟨b,hb,hwb⟩
    · exact (hn2 hg).elim
    have he : a=b := f.injective (Subtype.ext (hwa.trans hwb.symm))
    subst b
    exact Subtype.ext (ha.symm.trans hb)
  have hHo (u : W) : (univ.filter fun v : W=>H.Adj u v).card=k := by
    let g (h : G.Adj u.val x) : W := ⟨(f ⟨u.val,h⟩).val,hxout _⟩
    have hg (h : G.Adj u.val x) : ¬G.Adj u.val (g h).val := (hf ⟨u.val,h⟩).2
    have heq : (univ.filter fun v : W=>H.Adj u v) =
        univ.filter (fun v : W=>G.Adj u.val v.val ∨ ∃ h : G.Adj u.val x,v=g h) := by
      apply filter_congr
      intro v _
      change (G.Adj u.val v.val ∨ ∃ a : {w : V // G.Adj w x},a.val=u.val ∧ (f a).val=v.val) ↔ _
      constructor
      · rintro (h|⟨a,ha,hfa⟩)
        · exact Or.inl h
        · have hh : G.Adj u.val x := ha ▸ a.property
          have haa : a=⟨u.val,hh⟩ := Subtype.ext ha
          exact Or.inr ⟨hh,Subtype.ext (hfa.symm.trans (congrArg (fun z => (f z).val) haa))⟩
      · rintro (h|⟨hh,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨⟨u.val,hh⟩,rfl,(congrArg Subtype.val hv).symm⟩
    rw [heq,←replacement_card x (fun v=>G.Adj u.val v) g hg]
    exact ho u.val
  have hHi (v : W) : (univ.filter fun u : W=>H.Adj u v).card=k := by
    let g (h : G.Adj x v.val) : W := ⟨(f.symm ⟨v.val,h⟩).val,hxin _⟩
    have hg (h : G.Adj x v.val) : ¬G.Adj (g h).val v.val := by
      have hh := (hf (f.symm ⟨v.val,h⟩)).2
      rw [f.apply_symm_apply] at hh
      exact hh
    have heq : (univ.filter fun u : W=>H.Adj u v) =
        univ.filter (fun u : W=>G.Adj u.val v.val ∨ ∃ h : G.Adj x v.val,u=g h) := by
      apply filter_congr
      intro u _
      change (G.Adj u.val v.val ∨ ∃ a : {w : V // G.Adj w x},a.val=u.val ∧ (f a).val=v.val) ↔ _
      constructor
      · rintro (h|⟨a,ha,hfa⟩)
        · exact Or.inl h
        · have hh : G.Adj x v.val := hfa ▸ (f a).property
          have hfa' : f a=⟨v.val,hh⟩ := Subtype.ext hfa
          have hsym : f.symm ⟨v.val,hh⟩=a := by rw [←hfa',f.symm_apply_apply]
          exact Or.inr ⟨hh,Subtype.ext (ha.symm.trans (congrArg Subtype.val hsym).symm)⟩
      · rintro (h|⟨hh,hu⟩)
        · exact Or.inl h
        · refine Or.inr ⟨f.symm ⟨v.val,hh⟩,(congrArg Subtype.val hu).symm,?_⟩
          rw [f.apply_symm_apply]
    rw [heq,←replacement_card x (fun u=>G.Adj u v.val) g hg]
    exact hi v.val
  obtain ⟨len,cyc,hc,hd⟩ := step H hHl hHo hHi
  exact lift_family G x H hl hshort hout hin _ len cyc hc hd


lemma hall_obstruction {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ)
    (ho : ∀ v,(univ.filter fun w=>G.Adj v w).card=k)
    (hi : ∀ v,(univ.filter fun w=>G.Adj w v).card=k) (x : V)
    (hno : ¬∃ f : {u : V // G.Adj u x} ≃ {v : V // G.Adj x v},
      ∀ u,u.val≠(f u).val ∧ ¬G.Adj u.val (f u).val) :
    ∃ A : Finset {u : V // G.Adj u x}, ∃ B : Finset {v : V // G.Adj x v},
      k < A.card+B.card ∧ ∀ a∈A,∀ b∈B,a.val=b.val ∨ G.Adj a.val b.val := by
  classical
  let I := {u : V // G.Adj u x}
  let O := {v : V // G.Adj x v}
  let r (u : I) (v : O) : Prop := u.val≠v.val ∧ ¬G.Adj u.val v.val
  have hI : Fintype.card I=k := (Fintype.card_subtype _).trans (hi x)
  have hO : Fintype.card O=k := (Fintype.card_subtype _).trans (ho x)
  have hHall : ∃ A : Finset I,(univ.filter fun v : O=>∃ u∈A,r u v).card<A.card := by
    by_contra! h
    obtain ⟨f,hf,hcompat⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp h
    have hbij : Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hI.trans hO.symm⟩
    exact hno ⟨Equiv.ofBijective f hbij,hcompat⟩
  obtain ⟨A,hA⟩ := hHall
  let B : Finset O := univ.filter (fun v=>¬∃ u∈A,r u v)
  have hcard : (univ.filter fun v : O=>∃ u∈A,r u v).card+B.card=k := by
    rw [show B=univ.filter (fun v : O=>¬∃ u∈A,r u v) by rfl,
      card_filter_add_card_filter_not,card_univ,hO]
  refine ⟨A,B,by omega,?_⟩
  intro a ha b hb
  have hn := (mem_filter.mp hb).2
  by_contra! h
  exact hn ⟨a,ha,h⟩

lemma delete_degree {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] {m : ℕ} {c : Fin m→V} (hc : IsDirectedCycle G c) (u : V) :
    (univ.filter fun v=>G.Adj u v ∧ (u,v)∉arcSet c).card+
        (if u∈Set.range c then 1 else 0) = (univ.filter fun v=>G.Adj u v).card ∧
    (univ.filter fun v=>G.Adj v u ∧ (v,u)∉arcSet c).card+
        (if u∈Set.range c then 1 else 0) = (univ.filter fun v=>G.Adj v u).card := by
  classical
  let O := univ.filter fun v=>G.Adj u v ∧ (u,v)∈arcSet c
  let I := univ.filter fun v=>G.Adj v u ∧ (v,u)∈arcSet c
  have hO1 : O.card≤1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨i,hi⟩ := (mem_filter.mp hv).2.2
    obtain ⟨j,hj⟩ := (mem_filter.mp hw).2.2
    have he := hc.2.1 ((Prod.mk.inj hi).1.trans (Prod.mk.inj hj).1.symm)
    subst j
    exact (Prod.mk.inj hi).2.symm.trans (Prod.mk.inj hj).2
  have hI1 : I.card≤1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨i,hi⟩ := (mem_filter.mp hv).2.2
    obtain ⟨j,hj⟩ := (mem_filter.mp hw).2.2
    have he := (finRotate m).injective (hc.2.1
      ((Prod.mk.inj hi).2.trans (Prod.mk.inj hj).2.symm))
    subst j
    exact (Prod.mk.inj hi).1.symm.trans (Prod.mk.inj hj).1
  have hO : O.card=(if u∈Set.range c then 1 else 0) := by
    by_cases h : u∈Set.range c
    · obtain ⟨i,hi⟩ := h
      have hn : O.Nonempty := ⟨c (finRotate m i),mem_filter.mpr
        ⟨mem_univ _,hi ▸ hc.2.2 i,⟨i,Prod.ext hi rfl⟩⟩⟩
      have hpos := card_pos.mpr hn
      rw [if_pos ⟨i,hi⟩]
      omega
    · rw [if_neg h,card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨i,hi⟩ := (mem_filter.mp hv).2.2
      exact h ⟨i,(Prod.mk.inj hi).1⟩
  have hI : I.card=(if u∈Set.range c then 1 else 0) := by
    by_cases h : u∈Set.range c
    · obtain ⟨i,hi⟩ := h
      let j := (finRotate m).symm i
      have hj : c (finRotate m j)=u := (congrArg c ((finRotate m).apply_symm_apply i)).trans hi
      have hn : I.Nonempty := ⟨c j,mem_filter.mpr
        ⟨mem_univ _,hj ▸ hc.2.2 j,⟨j,Prod.ext rfl hj⟩⟩⟩
      have hpos := card_pos.mpr hn
      rw [if_pos ⟨i,hi⟩]
      omega
    · rw [if_neg h,card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨i,hi⟩ := (mem_filter.mp hv).2.2
      exact h ⟨finRotate m i,(Prod.mk.inj hi).2⟩
  have ho := card_filter_add_card_filter_not (s:=univ.filter fun v=>G.Adj u v)
    (fun v=>(u,v)∈arcSet c)
  have hi := card_filter_add_card_filter_not (s:=univ.filter fun v=>G.Adj v u)
    (fun v=>(v,u)∈arcSet c)
  simp only [filter_filter] at ho hi
  change O.card+(univ.filter fun v=>G.Adj u v ∧ (u,v)∉arcSet c).card=_ at ho
  change I.card+(univ.filter fun v=>G.Adj v u ∧ (v,u)∉arcSet c).card=_ at hi
  rw [hO] at ho
  rw [hI] at hi
  exact ⟨by omega,by omega⟩

lemma balanced_cycle {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hl : ∀ v,¬G.Adj v v)
    (hb : ∀ v,(univ.filter fun w=>G.Adj v w).card=(univ.filter fun w=>G.Adj w v).card)
    (hn : ∃ u v,G.Adj u v) : ∃ m : ℕ, ∃ c : Fin m→V, IsDirectedCycle G c := by
  have hnext (u v : V) (h : G.Adj u v) : ∃ w,G.Adj v w := by
    have hi : 0<(univ.filter fun w=>G.Adj w v).card :=
      card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rw [←hb v] at hi
    obtain ⟨w,hw⟩ := card_pos.mp hi
    exact ⟨w,(mem_filter.mp hw).2⟩
  obtain ⟨m,c,hc,_⟩ := cycle_of_closed_relation G G.Adj (fun _ _ h=>h) hl hn hnext
  exact ⟨m,c,hc⟩

lemma two_degree_reciprocal {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hl : ∀ v,¬G.Adj v v)
    (ho : ∀ v,(univ.filter fun w=>G.Adj v w).card=2)
    (hi : ∀ v,(univ.filter fun w=>G.Adj w v).card=2)
    (x y : V) (hxy : G.Adj x y) (hyx : G.Adj y x) :
    ∃ (len : Fin 3→ℕ) (cyc : ∀ j,Fin (len j)→V),
      (∀ j,IsDirectedCycle G (cyc j)) ∧
      ∀ i j,i≠j→Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  classical
  have hne : x≠y := by intro h;subst y;exact hl x hxy
  let c : Fin 2→V := ![x,y]
  have hrot0 : finRotate 2 0=1 := by decide
  have hrot1 : finRotate 2 1=0 := by decide
  have hc : IsDirectedCycle G c := by
    refine ⟨by decide,?_,?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp [c] at h ⊢
      · exact (hne h).elim
      · exact (hne h.symm).elim
    · intro i
      fin_cases i
      · simpa [c,hrot0] using hxy
      · simpa [c,hrot1] using hyx
  have hcard : ((univ.filter fun v=>G.Adj x v).erase y).card=1 := by
    have hy : y∈univ.filter (fun v=>G.Adj x v) := mem_filter.mpr ⟨mem_univ _,hxy⟩
    have h := card_erase_add_one hy
    rw [ho] at h
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<((univ.filter fun v=>G.Adj x v).erase y).card)
  have hzy := (mem_erase.mp hz).1
  have hzx : z≠x := by intro h;subst z;exact hl x (mem_filter.mp (mem_erase.mp hz).2).2
  have hzc : z∉Set.range c := by
    rintro ⟨i,he⟩
    fin_cases i <;> simp [c] at he
    · exact hzx he.symm
    · exact hzy he.symm
  let D : Digraph V := ⟨fun u v=>G.Adj u v ∧ (u,v)∉arcSet c⟩
  have hDl (v : V) : ¬D.Adj v v := fun h=>hl v h.1
  have hDb (v : V) : (univ.filter fun w=>D.Adj v w).card=(univ.filter fun w=>D.Adj w v).card := by
    have hh := delete_degree G hc v
    rw [ho,hi] at hh
    change _ + _ = 2 ∧ _ + _ = 2 at hh
    dsimp only [D]
    omega
  have hDz : (univ.filter fun w=>D.Adj z w).card=2 := by
    have hh := (delete_degree G hc z).1
    rw [if_neg hzc,add_zero,ho] at hh
    exact hh
  obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0<(univ.filter fun w=>D.Adj z w).card)
  obtain ⟨m,d,hd⟩ := balanced_cycle D hDl hDb ⟨z,w,(mem_filter.mp hw).2⟩
  let E : Digraph V := ⟨fun u v=>D.Adj u v ∧ (u,v)∉arcSet d⟩
  have hEl (v : V) : ¬E.Adj v v := fun h=>hDl v h.1
  have hEb (v : V) : (univ.filter fun w=>E.Adj v w).card=(univ.filter fun w=>E.Adj w v).card := by
    have hh := delete_degree D hd v
    have he := hDb v
    dsimp only [E]
    omega
  have hEz : 0<(univ.filter fun w=>E.Adj z w).card := by
    have hh := (delete_degree D hd z).1
    rw [hDz] at hh
    dsimp only [E]
    split_ifs at hh <;> omega
  obtain ⟨w',hw'⟩ := card_pos.mp hEz
  obtain ⟨n,e,he⟩ := balanced_cycle E hEl hEb ⟨z,w',(mem_filter.mp hw').2⟩
  have hdG : IsDirectedCycle G d := ⟨hd.1,hd.2.1,fun i=>(hd.2.2 i).1⟩
  have heG : IsDirectedCycle G e := ⟨he.1,he.2.1,fun i=>(he.2.2 i).1.1⟩
  have hcd : Disjoint (arcSet c) (arcSet d) := Set.disjoint_left.mpr fun a ha hb=>
    (arc_adj D hd a hb).2 ha
  have hce : Disjoint (arcSet c) (arcSet e) := Set.disjoint_left.mpr fun a ha hb=>
    (arc_adj E he a hb).1.2 ha
  have hde : Disjoint (arcSet d) (arcSet e) := Set.disjoint_left.mpr fun a ha hb=>
    (arc_adj E he a hb).2 ha
  let C : Fin 3→Σ m : ℕ,Fin m→V := ![⟨2,c⟩,⟨m,d⟩,⟨n,e⟩]
  refine ⟨fun j=>(C j).1,fun j=>(C j).2,?_,?_⟩
  · intro j
    fin_cases j <;> simp [C, hc, hdG, heG]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [C,hcd,hce,hde,hcd.symm,hce.symm,hde.symm] at hij ⊢


lemma strict_defect_sizes {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hl : ∀ v,¬G.Adj v v)
    (ho : ∀ v,(univ.filter fun w=>G.Adj v w).card=k)
    (hi : ∀ v,(univ.filter fun w=>G.Adj w v).card=k)
    (x : V) (A : Finset {u : V // G.Adj u x}) (B : Finset {v : V // G.Adj x v})
    (hab : k < A.card+B.card) (he : ∀ a∈A,∀ b∈B,G.Adj a.val b.val) :
    3≤k ∧ A.card<k ∧ B.card<k := by
  classical
  have hA : A.card≤k := (card_le_univ A).trans_eq ((Fintype.card_subtype _).trans (hi x))
  have hB : B.card≤k := (card_le_univ B).trans_eq ((Fintype.card_subtype _).trans (ho x))
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<A.card)
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0<B.card)
  have hBlt : B.card<k := by
    have hsub : insert x (B.image Subtype.val) ⊆ univ.filter (fun v=>G.Adj a.val v) := by
      intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact mem_filter.mpr ⟨mem_univ _,a.property⟩
      · obtain ⟨b',hb',rfl⟩ := mem_image.mp hv
        exact mem_filter.mpr ⟨mem_univ _,he a ha b' hb'⟩
    have hnot : x∉B.image Subtype.val := by
      intro h
      obtain ⟨b',_,hb'⟩ := mem_image.mp h
      have hh := b'.property
      rw [hb'] at hh
      exact hl x hh
    have h := card_le_card hsub
    rw [card_insert_of_notMem hnot,card_image_of_injective _ Subtype.val_injective,ho] at h
    omega
  have hAlt : A.card<k := by
    have hsub : insert x (A.image Subtype.val) ⊆ univ.filter (fun v=>G.Adj v b.val) := by
      intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact mem_filter.mpr ⟨mem_univ _,b.property⟩
      · obtain ⟨a',ha',rfl⟩ := mem_image.mp hv
        exact mem_filter.mpr ⟨mem_univ _,he a' ha' b hb⟩
    have hnot : x∉A.image Subtype.val := by
      intro h
      obtain ⟨a',_,ha'⟩ := mem_image.mp h
      have hh := a'.property
      rw [ha'] at hh
      exact hl x hh
    have h := card_le_card hsub
    rw [card_insert_of_notMem hnot,card_image_of_injective _ Subtype.val_injective,hi] at h
    omega
  exact ⟨by omega,hAlt,hBlt⟩


-- The following symmetric case is adapted from @Oceanswave's merged proof
-- of opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R1.H1.
lemma symmetric_pack {V : Type} [Fintype V] [DecidableEq V] [hne : Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hloop : ∀ v,¬G.Adj v v)
    (hout : ∀ v,(univ.filter fun w=>G.Adj v w).card=k)
    (hsym : ∀ u v,G.Adj u v→G.Adj v u) :
    ∃ (len : Fin ((k+1).choose 2)→ℕ) (cyc : ∀ j,Fin (len j)→V),
      (∀ j,IsDirectedCycle G (cyc j)) ∧
      ∀ i j,i≠j→Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  let H : SimpleGraph V := { Adj := G.Adj, symm := ⟨fun _ _ h => hsym _ _ h⟩, loopless := ⟨hloop⟩ }
  have hdeg : ∀ v : V, H.degree v = k := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hout v]
    congr 1
    ext w
    rw [H.mem_neighborFinset v w, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ w, h⟩, fun h => h.2⟩
  have hcardV : k + 1 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := hne
    have hnot : v₀ ∉ Finset.univ.filter (fun w => G.Adj v₀ w) := fun h =>
      hloop v₀ ((Finset.mem_filter).mp h).2
    have hins : (insert v₀ (Finset.univ.filter (fun w => G.Adj v₀ w))).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hnot, hout v₀]
    rw [← hins, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hedge : (k + 1).choose 2 ≤ H.edgeFinset.card := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : V, H.degree v = Fintype.card V * k := by
      simp_rw [hdeg]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hmul : (k + 1) * k ≤ 2 * H.edgeFinset.card := by
      calc (k + 1) * k ≤ Fintype.card V * k := Nat.mul_le_mul_right k hcardV
        _ = 2 * H.edgeFinset.card := hsum.symm.trans hhand
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    omega
  let eqv : H.edgeFinset ≃ Fin H.edgeFinset.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe H.edgeFinset)
  let edge : Fin ((k + 1).choose 2) → H.edgeFinset := fun j => eqv.symm (Fin.castLE hedge j)
  let p : Fin ((k + 1).choose 2) → V × V := fun j => (edge j).1.out
  have hmk : ∀ j, s((p j).1, (p j).2) = (edge j).1 := fun j => (edge j).1.out_eq
  have hadj : ∀ j, G.Adj (p j).1 (p j).2 := fun j => by
    have hm : s((p j).1, (p j).2) ∈ H.edgeSet := by
      rw [hmk j]; exact H.mem_edgeFinset.mp (edge j).2
    exact H.mem_edgeSet.mp hm
  have h0 : finRotate 2 0 = 1 := finRotate_of_lt (by omega : 0 < 1)
  have h1 : finRotate 2 1 = 0 := finRotate_last
  have hfin2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun ⟨v, hv⟩ => by
    rcases v with _ | _ | _
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let cyc : ∀ _j : Fin ((k + 1).choose 2), Fin 2 → V :=
    fun j i => if i = 0 then (p j).1 else (p j).2
  have hcyc0 : ∀ j, cyc j 0 = (p j).1 := fun _ => if_pos rfl
  have hcyc1 : ∀ j, cyc j 1 = (p j).2 := fun _ => if_neg h10
  refine ⟨fun _ => 2, cyc, ?_, ?_⟩
  · intro j
    refine ⟨le_rfl, ?_, ?_⟩
    · intro a b hab
      rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
      · rfl
      · rw [hcyc0, hcyc1] at hab; exact absurd hab (H.ne_of_adj (hadj j))
      · rw [hcyc1, hcyc0] at hab; exact absurd hab.symm (H.ne_of_adj (hadj j))
      · rfl
    · intro i
      rcases hfin2 i with rfl | rfl
      · rw [h0, hcyc0, hcyc1]; exact hadj j
      · rw [h1, hcyc1, hcyc0]; exact hsym _ _ (hadj j)
  · intro i j hij
    refine (Set.disjoint_left).mpr ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have hsym2 : ∀ l (t : Fin 2), s(cyc l t, cyc l (finRotate 2 t)) = (edge l).1 := by
      intro l t
      rcases hfin2 t with rfl | rfl
      · rw [h0, hcyc0, hcyc1, hmk l]
      · rw [h1, hcyc1, hcyc0, Sym2.eq_swap, hmk l]
    have heq : (edge j).1 = (edge i).1 := by
      calc (edge j).1 = s(cyc j b, cyc j (finRotate 2 b)) := (hsym2 j b).symm
        _ = s(cyc i a, cyc i (finRotate 2 a)) := congrArg (fun q : V × V => s(q.1, q.2)) hb
        _ = (edge i).1 := hsym2 i a
    have hcast : Fin.castLE hedge j = Fin.castLE hedge i := eqv.symm.injective (Subtype.ext heq)
    exact hij (Fin.ext (congrArg Fin.val hcast).symm)

/-- Oriented irreducible case: strict Hall obstruction creates a complete A→B. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 3 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    (∀ u v, G.Adj u v → ¬G.Adj v u) →
    (∀ x : V, ∃ A : Finset {u : V // G.Adj u x}, ∃ B : Finset {v : V // G.Adj x v},
      k < A.card+B.card ∧ A.card < k ∧ B.card < k ∧ ∀ a∈A, ∀ b∈B, G.Adj a.val b.val) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- Mixed irreducible case with both an opposite-arc pair and an asymmetric arc. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 3 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    (∃ u v, G.Adj u v ∧ G.Adj v u) →
    (∃ u v, G.Adj u v ∧ ¬G.Adj v u) →
    (∀ x : V, ∃ A : Finset {u : V // G.Adj u x}, ∃ B : Finset {v : V // G.Adj x v},
      k < A.card+B.card ∧ ∀ a∈A, ∀ b∈B, a.val=b.val ∨ G.Adj a.val b.val) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2.H2 := by
  intro h1 h2
  have go : ∀ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : Digraph V) [DecidableRel G.Adj] (k : ℕ), Fintype.card V=N → 2≤k →
      (∀ v,¬G.Adj v v) →
      (∀ v,(univ.filter fun w=>G.Adj v w).card=k) →
      (∀ v,(univ.filter fun w=>G.Adj w v).card=k) →
      ∃ (len : Fin ((k+1).choose 2)→ℕ) (cyc : ∀ j,Fin (len j)→V),
        (∀ j,IsDirectedCycle G (cyc j)) ∧
        ∀ i j,i≠j→Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro V _ _ _ G _ k hcard hk hl ho hi
      classical
      by_cases hs : ∃ x : V, ∃ f : {u : V // G.Adj u x} ≃ {v : V // G.Adj x v},
          ∀ u,u.val≠(f u).val ∧ ¬G.Adj u.val (f u).val
      · obtain ⟨x,f,hf⟩ := hs
        have hpos : 0<(univ.filter fun w=>G.Adj x w).card := by rw [ho];omega
        obtain ⟨y,hy⟩ := card_pos.mp hpos
        have hyx : y≠x := by intro h;subst y;exact hl x (mem_filter.mp hy).2
        letI : Nonempty {v : V // v≠x} := ⟨y,hyx⟩
        have hlt : Fintype.card {v : V // v≠x}<N := by
          rw [←hcard]
          apply Fintype.card_lt_of_injective_not_surjective (Subtype.val : {v : V // v≠x}→V)
            Subtype.val_injective
          intro hh
          obtain ⟨z,hz⟩ := hh x
          exact z.property hz
        refine suppress G k hl ho hi x f hf ?_
        intro H _ hHl hHo hHi
        exact ih _ hlt _ H k rfl hk hHl hHo hHi
      · have hobs (x : V) : ∃ A : Finset {u : V // G.Adj u x},
            ∃ B : Finset {v : V // G.Adj x v}, k<A.card+B.card ∧
              ∀ a∈A,∀ b∈B,a.val=b.val ∨ G.Adj a.val b.val :=
          hall_obstruction G k ho hi x (fun h => hs ⟨x,h⟩)
        by_cases hor : ∀ u v,G.Adj u v→¬G.Adj v u
        · have hstrict (x : V) : ∃ A : Finset {u : V // G.Adj u x},
              ∃ B : Finset {v : V // G.Adj x v}, k < A.card+B.card ∧
              A.card < k ∧ B.card < k ∧ ∀ a∈A,∀ b∈B,G.Adj a.val b.val := by
            obtain ⟨A,B,hab,hedge⟩ := hobs x
            have he : ∀ a∈A,∀ b∈B,G.Adj a.val b.val := by
              intro a ha b hb
              rcases hedge a ha b hb with he|he
              · have hax := a.property
                have hxb := b.property
                rw [he] at hax
                exact (hor b.val x hax hxb).elim
              · exact he
            obtain ⟨_,ha,hb⟩ := strict_defect_sizes G k hl ho hi x A B hab he
            exact ⟨A,B,hab,ha,hb,he⟩
          obtain ⟨A,B,hab,ha,hb,_⟩ := hstrict (Classical.choice ‹Nonempty V›)
          exact h1 V G k (by omega) hl ho hi hor hstrict
        · push Not at hor
          by_cases hk3 : 3≤k
          · by_cases hsym : ∀ u v,G.Adj u v→G.Adj v u
            · exact symmetric_pack G k hl ho hsym
            · push Not at hsym
              exact h2 V G k hk3 hl ho hi hor hsym hobs
          · have hk2 : k=2 := by omega
            subst k
            obtain ⟨x,y,hxy,hyx⟩ := hor
            rw [show (2+1:ℕ).choose 2=3 by decide]
            exact two_degree_reciprocal G hl ho hi x y hxy hyx
  intro V _ _ _ G _ k hk hl ho hi
  exact go _ V G k rfl hk hl ho hi

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R1
