import OMAStatements.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

-- Reduction opg-non-edges-vs-feedback-edge-sets-in-digraphs.R3 of Non-edges vs. feedback edge sets in digraphs
-- Credit: @chenran818
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs
open Finset Function
open scoped Classical

private theorem loopless {V : Type} (G : Digraph V) (h : ∀ m (c : Fin m→V), m  ≤  3 → ¬IsDirectedCycle G c)
    (v : V) : ¬G.Adj v v := by
  intro hv
  apply h 1 (fun _ => v) (by decide)
  exact ⟨by decide,fun a b _ => Subsingleton.elim a b,fun _ => hv⟩

private theorem nodigon {V : Type} (G : Digraph V) (h : ∀ m (c : Fin m→V), m  ≤  3 → ¬IsDirectedCycle G c)
    {u v : V} (huv : G.Adj u v) : ¬G.Adj v u := by
  classical
  intro hvu
  have hn : u≠v := fun e => loopless G h v (e ▸ huv)
  apply h 2 ![u,v] (by decide)
  refine ⟨by decide,?_,?_⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact huv
    · exact hvu

private theorem notriangle {V : Type} (G : Digraph V) (h : ∀ m (c : Fin m→V), m  ≤  3 → ¬IsDirectedCycle G c)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) : ¬G.Adj w u := by
  classical
  intro hwu
  have h1 : u≠v := fun e => loopless G h v (e ▸ huv)
  have h2 : v≠w := fun e => loopless G h w (e ▸ hvw)
  have h3 : w≠u := fun e => loopless G h u (e ▸ hwu)
  apply h 3 ![u,v,w] (by decide)
  refine ⟨by decide,?_,?_⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    · exact huv
    · exact hvw
    · exact hwu

private theorem acyclic_of_rank {V : Type} (G : Digraph V) (r : V→ℕ)
    (h : ∀ a b, G.Adj a b → r a < r b) :
    ∀ m (c : Fin m→V), ¬IsDirectedCycle G c := by
  intro m c hc
  have hm := hc.1
  have hlt : (∑ i : Fin m, r (c i)) < ∑ i : Fin m, r (c (finRotate m i)) := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
    · intro i _
      exact h _ _ (hc.2.2 i)
  have he : (∑ i : Fin m, r (c (finRotate m i))) = ∑ i : Fin m, r (c i) :=
    Equiv.sum_comp (finRotate m) (fun i => r (c i))
  omega

private theorem one_vertex_rank {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj]
    (hshort : ∀ m (c : Fin m→V), m  ≤  3 → ¬IsDirectedCycle G c)
    (v : V) (r : V→ℕ) (hr : Function.Injective r)
    (hord : ∀ a b, a≠v → b≠v → G.Adj a b → r a < r b) :
    ∃ F : Finset (V×V), (∀ p∈F, G.Adj p.1 p.2) ∧
      (∀ m (c : Fin m→V), ¬IsDirectedCycle (deleteArcs G F) c) ∧
      4*F.card  ≤  orderedNonEdges G := by
  classical
  let O := univ.filter (fun w => G.Adj v w)
  let I := univ.filter (fun u => G.Adj u v)
  have ho (w : V) : w∈O ↔ G.Adj v w := by simp [O]
  have hi (u : V) : u∈I ↔ G.Adj u v := by simp [I]
  have ho_ne (w : V) (hw : w∈O) : w≠v := by intro e; subst w; exact loopless G hshort v ((ho v).mp hw)
  have hi_ne (u : V) (hu : u∈I) : u≠v := by intro e; subst u; exact loopless G hshort v ((hi v).mp hu)
  have hdisj (w : V) (hw : w∈O) (hu : w∈I) : False :=
    nodigon G hshort ((ho w).mp hw) ((hi w).mp hu)
  have hforb (w u : V) (hw : w∈O) (hu : u∈I) : ¬G.Adj w u :=
    notriangle G hshort ((hi u).mp hu) ((ho w).mp hw)
  let K := univ.sup r+1
  have hrK (a : V) : r a < K := by
    have h := Finset.le_sup (f:=r) (Finset.mem_univ a)
    dsimp [K]
    omega
  by_cases hN : ∃ x : V, x≠v ∧ ¬G.Adj v x ∧ ¬G.Adj x v
  swap
  · have hall (x : V) (hx : x≠v) : x∈O ∨ x∈I := by
      by_contra! h
      exact hN ⟨x,hx,fun h'=>h.1 ((ho x).mpr h'),fun h'=>h.2 ((hi x).mpr h')⟩
    let r' (a : V) := if a=v then K else if a∈I then r a else K+1+r a
    have hinc (a b : V) (hab : G.Adj a b) : r' a < r' b := by
      by_cases ha : a=v
      · subst a
        have hbo := (ho b).mpr hab
        have hbn := ho_ne b hbo
        have hbi : b∉I := fun h => hdisj b hbo h
        simp [r',hbn,hbi]; omega
      by_cases hb : b=v
      · subst b
        have hai := (hi a).mpr hab
        simpa [r',ha,hai] using hrK a
      by_cases hai : a∈I <;> by_cases hbi : b∈I
      · simpa [r',ha,hb,hai,hbi] using hord a b ha hb hab
      · simp only [r',if_neg ha,if_neg hb,if_pos hai,if_neg hbi]
        have := hrK a
        omega
      · have hao := (hall a ha).resolve_right hai
        exact False.elim (hforb a b hao hbi hab)
      · simpa [r',ha,hb,hai,hbi] using hord a b ha hb hab
    refine ⟨∅,by simp,?_,by simp⟩
    apply acyclic_of_rank (deleteArcs G ∅) r'
    intro a b hab
    exact hinc a b hab.1
  obtain ⟨x,hx,hxo,hxi⟩ := hN
  let lo (t : ℕ) := O.filter (fun w => r w < t)
  let hiI (t : ℕ) := I.filter (fun u => t  ≤  r u)
  let cost (t : ℕ) := (lo t).card+(hiI t).card
  have hex : ∃ k : ℕ, ∃ t : ℕ, cost t=k := ⟨cost 0,0,rfl⟩
  let k := Nat.find hex
  obtain ⟨t,ht⟩ := Nat.find_spec hex
  change cost t=k at ht
  have hk (s : ℕ) : k  ≤  cost s := Nat.find_min' hex ⟨s,rfl⟩
  let Fo := (lo t).image (fun w => (v,w))
  let Fi := (hiI t).image (fun u => (u,v))
  let F := Fo∪Fi
  have hFo (w : V) : (v,w)∈Fo ↔ w∈O ∧ r w < t := by
    simp [Fo,lo]
  have hFi (u : V) : (u,v)∈Fi ↔ u∈I ∧ t  ≤  r u := by
    simp [Fi,hiI]
  have hFdisj : Disjoint Fo Fi := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨u,hu,hh⟩ := Finset.mem_image.mp hf
    have hv : u=v := congrArg Prod.fst hh
    exact hi_ne u (Finset.mem_filter.mp hu).1 hv
  have hFcard : F.card=k := by
    dsimp [F]
    rw [Finset.card_union_of_disjoint hFdisj]
    have h1 : Fo.card=(lo t).card := Finset.card_image_of_injective _ (fun a b e => congrArg Prod.snd e)
    have h2 : Fi.card=(hiI t).card := Finset.card_image_of_injective _ (fun a b e => congrArg Prod.fst e)
    rw [h1,h2]
    exact ht
  have hFadj : ∀ p∈F, G.Adj p.1 p.2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
      exact (ho _).mp (Finset.mem_filter.mp hw).1
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
      exact (hi _).mp (Finset.mem_filter.mp hu).1
  let r' (a : V) := if a=v then 2*t else 2*r a+1
  have hinc (a b : V) (hab : (deleteArcs G F).Adj a b) : r' a < r' b := by
    obtain ⟨hG,hF⟩ := hab
    by_cases ha : a=v
    · subst a
      have hbo := (ho b).mpr hG
      have hbn := ho_ne b hbo
      have hlt : ¬r b < t := fun h => hF (Finset.mem_union_left _ ((hFo b).mpr ⟨hbo,h⟩))
      simp only [r',if_pos rfl,if_neg hbn]
      omega
    by_cases hb : b=v
    · subst b
      have hai := (hi a).mpr hG
      have hlt : ¬t  ≤  r a := fun h => hF (Finset.mem_union_right _ ((hFi a).mpr ⟨hai,h⟩))
      simp only [r',if_neg ha,if_pos rfl]
      omega
    simp only [r',if_neg ha,if_neg hb]
    have := hord a b ha hb hG
    omega
  refine ⟨F,hFadj,acyclic_of_rank _ r' hinc,?_⟩
  rw [hFcard]
  by_cases hk0 : k=0
  · simp [hk0]
  have hkO : k  ≤  O.card := by
    have he1 : lo K=O := by
      ext a
      simp [lo,hrK]
    have he2 : hiI K=∅ := by
      ext a
      have hh := hrK a
      simp [hiI,show ¬K  ≤  r a by omega]
    have h := hk K
    simpa [cost,he1,he2] using h
  have hO : O.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w0,hw0,hmin0⟩ := Finset.exists_min_image O r hO
  have lo0 : lo (r w0)=∅ := by
    ext w
    simp only [lo,Finset.mem_filter,Finset.notMem_empty,iff_false,not_and]
    intro hw
    exact not_lt_of_ge (hmin0 w hw)
  have hi0 : k  ≤  (hiI (r w0)).card := by
    have h := hk (r w0)
    simpa [cost,lo0] using h
  let P := (O.product I).filter (fun p : V×V => r p.1 < r p.2)
  have hp_mem (p : V×V) : p∈P ↔ p.1∈O ∧ p.2∈I ∧ r p.1 < r p.2 := by simp [P,and_assoc]
  have rowSub (w : V) (hw : w∈O) :
      ((hiI (r w)).image fun u => (w,u)) ⊆ P := by
    intro e he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hui,hru⟩ := Finset.mem_filter.mp hu
    have hne : w≠u := fun h => hdisj w hw (h ▸ hui)
    have hlt : r w < r u := lt_of_le_of_ne hru (fun h=>hne (hr h))
    exact (hp_mem _).mpr ⟨hw,hui,hlt⟩
  have hpcard : 2*k-1  ≤  P.card := by
    by_cases hk1 : k=1
    · have hle := Finset.card_le_card (rowSub w0 hw0)
      rw [Finset.card_image_of_injective _ (fun a b e=> congrArg Prod.snd e)] at hle
      omega
    have hT : (O.erase w0).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw0]; omega)
    obtain ⟨w1,hw1,hmin1⟩ := Finset.exists_min_image (O.erase w0) r hT
    have h01 := (Finset.mem_erase.mp hw1).1
    have hw1' := (Finset.mem_erase.mp hw1).2
    have hlt : r w0 < r w1 := lt_of_le_of_ne (hmin0 w1 hw1') (fun h => h01 (hr h).symm)
    have lo1 : lo (r w1)={w0} := by
      ext w
      simp only [lo,Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hw,h⟩
        by_contra hn
        exact (not_lt_of_ge (hmin1 w (Finset.mem_erase.mpr ⟨hn,hw⟩))) h
      · rintro rfl
        exact ⟨hw0,hlt⟩
    have hi1 : k  ≤  1+(hiI (r w1)).card := by
      have h := hk (r w1)
      simpa [cost,lo1] using h
    let P0 := (hiI (r w0)).image (fun u => (w0,u))
    let P1 := (hiI (r w1)).image (fun u => (w1,u))
    have hd : Disjoint P0 P1 := by
      apply Finset.disjoint_left.mpr
      intro e he hf
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hf
      exact h01 (congrArg Prod.fst h)
    have hs : P0∪P1⊆P := Finset.union_subset (rowSub w0 hw0) (rowSub w1 hw1')
    have hl := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint hd] at hl
    have he0 : P0.card=(hiI (r w0)).card := Finset.card_image_of_injective _ (fun a b e => congrArg Prod.snd e)
    have he1 : P1.card=(hiI (r w1)).card := Finset.card_image_of_injective _ (fun a b e => congrArg Prod.snd e)
    rw [he0,he1] at hl
    omega
  let Q := P.image Prod.swap
  have hQcard : Q.card=P.card := Finset.card_image_of_injective _ Prod.swap_injective
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hq
    have h1 := (hp_mem e).mp he
    have h2 := (hp_mem e.swap).mp hp
    exact hdisj e.1 h1.1 h2.2.1
  let E : Finset (V×V) := {(v,x),(x,v)}
  have hEcard : E.card=2 := by
    dsimp [E]
    rw [Finset.card_insert_of_notMem (by simp [hx,Ne.symm hx]),Finset.card_singleton]
  have hPE : Disjoint (P∪Q) E := by
    apply Finset.disjoint_left.mpr
    intro p hp he
    have hnot (e : V×V) (he : e∈P) : e.1≠v ∧ e.2≠v := by
      have h := (hp_mem e).mp he
      exact ⟨ho_ne _ h.1,hi_ne _ h.2.1⟩
    have hne' : p.1≠v ∧ p.2≠v := by
      rcases Finset.mem_union.mp hp with h|h
      · exact hnot p h
      · obtain ⟨e,heP,rfl⟩ := Finset.mem_image.mp h
        exact ⟨(hnot e heP).2,(hnot e heP).1⟩
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl <;> simp at hne'
  have hNE (p : V×V) (hp : p∈P) : p.1≠p.2 ∧ ¬G.Adj p.1 p.2 ∧ ¬G.Adj p.2 p.1 := by
    have h := (hp_mem p).mp hp
    refine ⟨fun e=>hdisj p.1 h.1 (e ▸ h.2.1),hforb _ _ h.1 h.2.1,?_⟩
    intro hG
    exact (not_lt_of_ge h.2.2.le) (hord _ _ (hi_ne _ h.2.1) (ho_ne _ h.1) hG)
  have hs : (P∪Q)∪E ⊆ univ.filter (fun p : V×V => p.1≠p.2 ∧ ¬G.Adj p.1 p.2 ∧ ¬G.Adj p.2 p.1) := by
    intro p hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hp with hp|hp
    · rcases Finset.mem_union.mp hp with hp|hp
      · exact hNE p hp
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
        have h := hNE e he
        exact ⟨Ne.symm h.1,h.2.2,h.2.1⟩
    · simp only [E,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact ⟨Ne.symm hx,hxo,hxi⟩
      · exact ⟨hx,hxi,hxo⟩
  have hle := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hPE,Finset.card_union_of_disjoint hPQ,hQcard,hEcard] at hle
  unfold orderedNonEdges
  omega

/-- Every nonempty finite digraph without a directed cycle has a sink.
A successor function otherwise has a periodic point, whose minimal
period gives an injective directed cycle. -/
private theorem exists_sink {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (h : ∀ m (c : Fin m→V), ¬IsDirectedCycle G c) :
    ∃ v : V, ∀ w : V, ¬G.Adj v w := by
  classical
  by_contra! hn
  choose f hf using hn
  let x : V := Classical.choice (inferInstance : Nonempty V)
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  have hper : ∃ y : V, ∃ k : ℕ, 0 < k ∧ Function.IsPeriodicPt f k y := by
    rcases lt_or_gt_of_ne hne with hij|hji
    · refine ⟨f^[i] x,j-i,by omega,?_⟩
      change f^[j-i] (f^[i] x)=f^[i] x
      rw [←Function.iterate_add_apply,Nat.sub_add_cancel hij.le]
      exact he.symm
    · refine ⟨f^[j] x,i-j,by omega,?_⟩
      change f^[i-j] (f^[j] x)=f^[j] x
      rw [←Function.iterate_add_apply,Nat.sub_add_cancel hji.le]
      exact he
  obtain ⟨y,k,hk,hperiod⟩ := hper
  let m := Function.minimalPeriod f y
  have hm : 0 < m := hperiod.minimalPeriod_pos hk
  let c (i : Fin m) := f^[i.val] y
  have hc : Function.Injective c := by
    intro i j e
    apply Fin.ext
    exact Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt e
  have he' : ∀ i : Fin m, G.Adj (c i) (c (finRotate m i)) := by
    intro i
    have he : c (finRotate m i)=f (c i) := by
      have hiter : f^[m] y=y := Function.iterate_minimalPeriod
      have hs : ∃ t : ℕ, m=t+1 := ⟨m-1,by omega⟩
      obtain ⟨t,ht⟩ := hs
      have hrot : (finRotate m i).val=(i.val+1)%m := by
        revert i
        rw [ht]
        intro i
        rw [coe_finRotate]
        split
        · rename_i hh
          subst i
          simp
        · rename_i hh
          have hlt := Fin.val_lt_last hh
          exact (Nat.mod_eq_of_lt (by omega)).symm
      dsimp [c]
      rw [hrot]
      change f^[(i.val+1)%Function.minimalPeriod f y] y=f (f^[i.val] y)
      rw [Function.iterate_mod_minimalPeriod_eq,Function.iterate_succ_apply']
    rw [he]
    exact hf _
  exact h m c ⟨by omega,hc,he'⟩

/-- Construct an injective topological ranking in the exact no-cycle encoding. -/
private theorem rank_exists {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    (h : ∀ m (c : Fin m→V), ¬IsDirectedCycle G c) :
    ∃ r : V→ℕ, Function.Injective r ∧ ∀ a b, G.Adj a b → r a < r b := by
  classical
  have all : ∀ n : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (D : Digraph W),
      Fintype.card W=n → (∀ m (c : Fin m→W), ¬IsDirectedCycle D c) →
      ∃ r : W→ℕ, Function.Injective r ∧ ∀ a b, D.Adj a b → r a < r b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ D hc hD
      by_cases hW : Nonempty W
      swap
      · refine ⟨fun _=>0,?_,?_⟩
        · intro a b _
          exact False.elim (hW ⟨a⟩)
        · intro a b _
          exact False.elim (hW ⟨a⟩)
      letI : Nonempty W := hW
      obtain ⟨s,hs⟩ := exists_sink D hD
      let U := {a : W // a≠s}
      let H : Digraph U := ⟨fun a b => D.Adj a.val b.val⟩
      have hH : ∀ m (c : Fin m→U), ¬IsDirectedCycle H c := by
        intro m c h
        exact hD m (fun i => (c i).val) ⟨h.1,fun i j e=>h.2.1 (Subtype.ext e),h.2.2⟩
      have hlt : Fintype.card U < n := by
        rw [←hc]
        apply Fintype.card_lt_of_injective_not_surjective (fun a : U => a.val) Subtype.val_injective
        intro hsurj
        obtain ⟨a,ha⟩ := hsurj s
        exact a.property ha
      obtain ⟨r,hr,hord⟩ := ih (Fintype.card U) hlt U H rfl hH
      let K := (univ : Finset U).sup r+1
      have hrk (a : U) : r a < K := by
        have h := Finset.le_sup (f:=r) (Finset.mem_univ a)
        dsimp [K]
        omega
      let R (a : W) := if ha : a≠s then r ⟨a,ha⟩ else K
      refine ⟨R,?_,?_⟩
      · intro a b e
        by_cases ha : a≠s <;> by_cases hb : b≠s
        · have h' : r ⟨a,ha⟩=r ⟨b,hb⟩ := by simpa [R,ha,hb] using e
          exact congrArg Subtype.val (hr h')
        · have h' : r ⟨a,ha⟩=K := by simpa only [R,dif_pos ha,dif_neg hb] using e
          have := hrk ⟨a,ha⟩
          omega
        · have h' : K=r ⟨b,hb⟩ := by simpa only [R,dif_neg ha,dif_pos hb] using e
          have := hrk ⟨b,hb⟩
          omega
        · push_neg at ha hb
          exact ha.trans hb.symm
      · intro a b hab
        have ha : a≠s := by intro h; subst a; exact hs b hab
        by_cases hb : b≠s
        · simpa [R,ha,hb] using hord ⟨a,ha⟩ ⟨b,hb⟩ hab
        · simpa only [R,dif_pos ha,dif_neg hb] using hrk ⟨a,ha⟩
  exact all _ V G rfl h

private theorem one_feedback_vertex {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj]
    (hshort : ∀ m (c : Fin m→V), m ≤ 3 → ¬IsDirectedCycle G c)
    (v : V) (h : ∀ m (c : Fin m→V), (∀ i, c i≠v) → ¬IsDirectedCycle G c) :
    ∃ F : Finset (V×V), (∀ p∈F, G.Adj p.1 p.2) ∧
      (∀ m (c : Fin m→V), ¬IsDirectedCycle (deleteArcs G F) c) ∧
      4*F.card ≤ orderedNonEdges G := by
  classical
  let W := {a : V // a≠v}
  let H : Digraph W := ⟨fun a b => G.Adj a.val b.val⟩
  have hH : ∀ m (c : Fin m→W), ¬IsDirectedCycle H c := by
    intro m c hc
    exact h m (fun i => (c i).val) (fun i=>(c i).property)
      ⟨hc.1,fun i j e => hc.2.1 (Subtype.ext e),hc.2.2⟩
  obtain ⟨r,hr,hord⟩ := rank_exists H hH
  let K := (univ : Finset W).sup r+1
  have hrk (a : W) : r a < K := by
    have h := Finset.le_sup (f:=r) (Finset.mem_univ a)
    dsimp [K]
    omega
  let R (a : V) := if ha : a≠v then r ⟨a,ha⟩ else K
  have hR : Function.Injective R := by
    intro a b e
    by_cases ha : a≠v <;> by_cases hb : b≠v
    · have h' : r ⟨a,ha⟩=r ⟨b,hb⟩ := by simpa [R,ha,hb] using e
      exact congrArg Subtype.val (hr h')
    · have h' : r ⟨a,ha⟩=K := by simpa only [R,dif_pos ha,dif_neg hb] using e
      have := hrk ⟨a,ha⟩
      omega
    · have h' : K=r ⟨b,hb⟩ := by simpa only [R,dif_neg ha,dif_pos hb] using e
      have := hrk ⟨b,hb⟩
      omega
    · push_neg at ha hb
      exact ha.trans hb.symm
  apply one_vertex_rank G hshort v R hR
  intro a b ha hb hab
  simpa [R,ha,hb] using hord ⟨a,ha⟩ ⟨b,hb⟩ hab

-- Residual case with two vertex-disjoint cycles.
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    (∃ (m n : ℕ) (c : Fin m → V) (d : Fin n → V),
      IsDirectedCycle G c ∧ IsDirectedCycle G d ∧ ∀ i j, c i ≠ d j) →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

-- Residual case with pairwise-intersecting cycles but no common vertex.
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    (∀ v : V, ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧ ∀ i, c i ≠ v) →
    (∀ (m n : ℕ) (c : Fin m → V) (d : Fin n → V),
      IsDirectedCycle G c → IsDirectedCycle G d → ∃ i j, c i = d j) →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

theorem main : H1 → H2 → type_of% @OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs.main := by
  intro h1 h2 V _ _ G _ hshort
  classical
  by_cases hacy : ∀ m (c : Fin m → V), ¬IsDirectedCycle G c
  · refine ⟨∅, by simp, ?_, by simp⟩
    intro m c hc
    exact hacy m c ⟨hc.1,hc.2.1,fun i => (hc.2.2 i).1⟩
  by_cases hv : ∃ v : V, ∀ m (c : Fin m → V), (∀ i,c i ≠ v) → ¬IsDirectedCycle G c
  · obtain ⟨v,hv⟩ := hv
    exact one_feedback_vertex G hshort v hv
  have hno : ∀ v : V, ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧ ∀ i,c i ≠ v := by
    intro v
    by_contra! h
    exact hv ⟨v, fun m c ha hc => by obtain ⟨i,hi⟩ := h m c hc; exact ha i hi⟩
  by_cases hdj : ∃ (m n : ℕ) (c : Fin m → V) (d : Fin n → V),
      IsDirectedCycle G c ∧ IsDirectedCycle G d ∧ ∀ i j,c i ≠ d j
  · exact h1 V G hshort hdj
  · apply h2 V G hshort hno
    intro m n c d hc hd
    by_contra! h
    exact hdj ⟨m,n,c,d,hc,hd,h⟩

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3
