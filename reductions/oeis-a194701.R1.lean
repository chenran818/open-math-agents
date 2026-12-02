import OMAStatements.S_oeis_a194701

-- Credit: @chenran818
-- On the northeast maximal-x+y frontier of the second-kind pattern, each
-- diagonal stage follows Pascal's triangle modulo two: the two outward axial
-- children lead to an exposed point exactly when precisely one parent exists.
-- Lucas's theorem therefore gives at least 2^k accepted axial edges at stage 2^(k+1).
-- Only the coupling of the third-kind pattern to the second-kind pattern remains.

namespace OMA.R_oeis_a194701_R1

open OMA.S_oeis_a194701

-- All full segments of the third-kind construction, identified by even-grid
-- endpoints, are exactly the second-kind segments.
def H1 : Prop :=
  ∀ n : ℕ, (pattern true n).filter (fun e =>
    e.1.1 % 2 = 0 ∧ e.1.2 % 2 = 0 ∧ e.2.1 % 2 = 0 ∧ e.2.2 % 2 = 0) =
    pattern false n

-- Stopped half-diagonals are never added at an even stage.
def H2 : Prop :=
  ∀ t : ℕ,
    ((pattern true (2*t+2)).filter (fun e =>
      ¬ (e.1.1 % 2 = 0 ∧ e.1.2 % 2 = 0 ∧ e.2.1 % 2 = 0 ∧ e.2.2 % 2 = 0))).card =
    ((pattern true (2*t+1)).filter (fun e =>
      ¬ (e.1.1 % 2 = 0 ∧ e.1.2 % 2 = 0 ∧ e.2.1 % 2 = 0 ∧ e.2.2 % 2 = 0))).card

open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
private theorem unbounded_axial_frontier : ∀ M : ℕ, ∃ t : ℕ, M < count false (2*t+2) := by
  let Grid (p:Point) : Prop := p.1%2=0 ∧ p.2%2=0
  let Axial (p q:Point) : Prop :=
    (q.1-p.1=0 ∧ (q.2-p.2=2 ∨ q.2-p.2= -2)) ∨
    (q.2-p.2=0 ∧ (q.1-p.1=2 ∨ q.1-p.1= -2))
  let Diag (p q:Point) : Prop :=
    (q.1-p.1=2 ∨ q.1-p.1= -2) ∧ (q.2-p.2=2 ∨ q.2-p.2= -2)
  let Long (e:Segment) : Prop :=
    Grid e.1 ∧ Grid e.2 ∧ (Axial e.1 e.2 ∨ Diag e.1 e.2)
  let AD (d:Point) : Prop :=
    (d.1=0 ∧ (d.2=1 ∨ d.2= -1)) ∨ (d.2=0 ∧ (d.1=1 ∨ d.1= -1))
  let DD (d:Point) : Prop :=
    (d.1=1 ∨ d.1= -1) ∧ (d.2=1 ∨ d.2= -1)
  let W (p:Point) : ℤ := p.1+p.2

  have seg_cases (p q:Point) : OMA.S_oeis_a194701.segment p q=(p,q) ∨ OMA.S_oeis_a194701.segment p q=(q,p) := by
    unfold OMA.S_oeis_a194701.segment
    split <;> simp

  have seg_symm (p q:Point) : OMA.S_oeis_a194701.segment p q=OMA.S_oeis_a194701.segment q p := by
    unfold OMA.S_oeis_a194701.segment
    split <;> split <;> try rfl
    all_goals
      rename_i h1 h2
      have h : p=q := by apply Prod.ext <;> omega
      simp [h]

  have ax_symm (p q:Point) : Axial p q ↔ Axial q p := by
    simp only [Axial]
    omega
  have diag_symm (p q:Point) : Diag p q ↔ Diag q p := by
    simp only [Diag]
    omega
  have ax_not_diag (p q:Point) (ha:Axial p q) : ¬Diag p q := by
    simp only [Axial, Diag] at *
    omega
  have seg_ax (p q:Point) : Axial (OMA.S_oeis_a194701.segment p q).1 (OMA.S_oeis_a194701.segment p q).2 ↔ Axial p q := by
    rcases seg_cases p q with h|h <;> rw [h] <;> simp [ax_symm]
  have seg_diag (p q:Point) : Diag (OMA.S_oeis_a194701.segment p q).1 (OMA.S_oeis_a194701.segment p q).2 ↔ Diag p q := by
    rcases seg_cases p q with h|h <;> rw [h] <;> simp [diag_symm]
  have grid_ext (p d:Point) (hp:Grid p) : Grid (extend p d 2) := by
    simp only [Grid, extend] at *
    try simp only [Prod.fst,Prod.snd]
    omega
  have axial_ext (p d:Point) (hd:AD d) : Axial p (extend p d 2) := by
    simp only [Axial, extend, AD] at *
    try simp only [Prod.fst,Prod.snd]
    omega
  have diag_ext (p d:Point) (hd:DD d) : Diag p (extend p d 2) := by
    simp only [Diag, extend, DD] at *
    try simp only [Prod.fst,Prod.snd]
    omega
  have long_ax (p d:Point) (hp:Grid p) (hd:AD d) : Long (fullSegment (p,d)) := by
    simp only [fullSegment, Long]
    have ht:=grid_ext p d hp
    have ha:=axial_ext p d hd
    rcases seg_cases p (extend p d 2) with h|h <;> rw [h]
    · exact ⟨hp,ht,Or.inl ha⟩
    · exact ⟨ht,hp,Or.inl ((ax_symm _ _).mp ha)⟩
  have long_diag (p d:Point) (hp:Grid p) (hd:DD d) : Long (fullSegment (p,d)) := by
    simp only [fullSegment, Long]
    have ht:=grid_ext p d hp
    have ha:=diag_ext p d hd
    rcases seg_cases p (extend p d 2) with h|h <;> rw [h]
    · exact ⟨hp,ht,Or.inr ha⟩
    · exact ⟨ht,hp,Or.inr ((diag_symm _ _).mp ha)⟩


  have sign_zero : Int.sign 0=0 := rfl
  have sign_two : Int.sign 2=1 := rfl
  have sign_neg_two : Int.sign (-2)=-1 := rfl
  have axial_branch (p q d:Point) (h:Axial q p)
      (hd:d∈branchDirections (Int.sign (p.1-q.1)) (Int.sign (p.2-q.2))) : DD d := by
    simp only [Axial] at h
    rcases h with ⟨hx,hy|hy⟩|⟨hy,hx|hx⟩ <;>
      simp only [hx,hy,sign_zero,sign_two,sign_neg_two,branchDirections,if_true,if_false,
        one_ne_zero,show (-1:ℤ) ≠ 0 by decide,Finset.mem_insert,Finset.mem_singleton] at hd <;>
      rcases hd with he|he <;> subst d <;> norm_num [DD]

  have diag_branch (p q d:Point) (h:Diag q p)
      (hd:d∈branchDirections (Int.sign (p.1-q.1)) (Int.sign (p.2-q.2))) : AD d := by
    simp only [Diag] at h
    rcases h with ⟨hx|hx,hy|hy⟩ <;>
      simp only [hx,hy,sign_zero,sign_two,sign_neg_two,branchDirections,if_true,if_false,
        one_ne_zero,show (-1:ℤ) ≠ 0 by decide,Finset.mem_insert,Finset.mem_singleton] at hd <;>
      rcases hd with he|he <;> subst d <;> norm_num [AD]

  have ax_w (p d:Point) (h:AD d) : W (extend p d 2) ≤ W p+2 := by
    simp only [W, extend, AD] at *
    try simp only [Prod.fst,Prod.snd]
    omega
  have diag_w (p d:Point) (h:DD d) : W (extend p d 2) ≤ W p+4 := by
    simp only [W, extend, DD] at *
    try simp only [Prod.fst,Prod.snd]
    omega

  have neighbor_iff {old:Finset Segment} {p q:Point} :
      q∈neighbors old p ↔ ∃ e∈old,(e.1=p ∧ e.2=q) ∨ (e.2=p ∧ e.1=q) := by
    unfold neighbors
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨e,⟨he,hp⟩,hq⟩
      by_cases h:e.1=p
      · exact ⟨e,he,Or.inl ⟨h,by simpa [h] using hq⟩⟩
      · exact ⟨e,he,Or.inr ⟨hp.resolve_left h,by simpa [h] using hq⟩⟩
    · rintro ⟨e,he,h⟩
      rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact ⟨e,⟨he,Or.inl h1⟩,by simp [h1,h2]⟩
      · refine ⟨e,⟨he,Or.inr h1⟩,?_⟩
        by_cases h:e.1=p
        · simp [h,h1,← h2]
        · have hq : q ≠ p := h2 ▸ h
          simp [h2,hq]

  have proposal_iff {old:Finset Segment} {p d:Point} :
      (p,d)∈proposals old ↔ (neighbors old p).card=1 ∧
        ∃ q∈neighbors old p,d∈branchDirections (Int.sign (p.1-q.1)) (Int.sign (p.2-q.2)) := by
    classical
    unfold proposals
    simp only [mem_biUnion]
    constructor
    · rintro ⟨v,hv,hmem⟩
      by_cases h:(neighbors old v).card=1
      · simp only [h,if_true,mem_biUnion,mem_image,Prod.mk.injEq] at hmem
        obtain ⟨q,hq,u,hu,rfl,rfl⟩ := hmem
        exact ⟨h,q,hq,hu⟩
      · simp [h] at hmem
    · rintro ⟨h,q,hq,hd⟩
      refine ⟨p,?_,?_⟩
      · obtain ⟨e,he,h⟩ := neighbor_iff.mp hq
        exact ⟨e,he,by rcases h with h|h <;> simp [h.1]⟩
      · simp only [h,if_true,mem_biUnion,mem_image]
        exact ⟨q,hq,d,hd,rfl⟩

  let Free (old:Finset Segment) : Finset Segment :=
    ((proposals old).image fullSegment).filter fun e=>∀ f∈old,clashes e f=false

  have free_iff (old:Finset Segment) (e:Segment) :
      e∈Free old ↔ (∃ p d:Point,(p,d)∈proposals old ∧ fullSegment (p,d)=e) ∧
        ∀ f∈old,clashes e f=false := by
    simp only [Free]
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨⟨p,d⟩,hp,he⟩,hf⟩;exact ⟨⟨p,d,hp,he⟩,hf⟩
    · rintro ⟨⟨p,d,hp,he⟩,hf⟩;exact ⟨⟨(p,d),hp,he⟩,hf⟩

  have added_false_iff (old:Finset Segment) (e:Segment) :
      e∈added false old ↔ e∈Free old ∧ ∀ f∈Free old,f ≠ e → clashes e f=false := by
    simp [added,withoutMutualClashes,Free]

  have parent_data {old:Finset Segment} (hL:∀ e∈old,Long e) {p d:Point}
      (hp:(p,d)∈proposals old) :
      Grid p ∧ ∃ q∈neighbors old p, (Axial q p ∧ DD d) ∨ (Diag q p ∧ AD d) := by
    obtain ⟨_,q,hq,hd⟩ := proposal_iff.mp hp
    obtain ⟨e,he,hend⟩ := neighbor_iff.mp hq
    obtain ⟨g1,g2,ha|ha⟩ := hL e he
    · rcases hend with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h1,h2] at ha
        exact ⟨h1 ▸ g1,q,hq,Or.inl ⟨(ax_symm _ _).mp ha,axial_branch _ _ _ ((ax_symm _ _).mp ha) hd⟩⟩
      · rw [h1,h2] at ha
        exact ⟨h1 ▸ g2,q,hq,Or.inl ⟨ha,axial_branch _ _ _ ha hd⟩⟩
    · rcases hend with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h1,h2] at ha
        exact ⟨h1 ▸ g1,q,hq,Or.inr ⟨(diag_symm _ _).mp ha,diag_branch _ _ _ ((diag_symm _ _).mp ha) hd⟩⟩
      · rw [h1,h2] at ha
        exact ⟨h1 ▸ g2,q,hq,Or.inr ⟨ha,diag_branch _ _ _ ha hd⟩⟩

  have free_long {old:Finset Segment} (hL:∀ e∈old,Long e) {e:Segment} (he:e∈Free old) : Long e := by
    obtain ⟨⟨p,d,hp,rfl⟩,_⟩ := (free_iff old e).mp he
    obtain ⟨hg,q,hq,h|h⟩ := parent_data hL hp
    · exact long_diag p d hg h.2
    · exact long_ax p d hg h.2

  have pattern_long : ∀ n:ℕ,∀ e∈pattern false n,Long e := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro e he
      cases n with
      | zero => simp [pattern] at he
      | succ n =>
        cases n with
        | zero =>
          simp only [pattern,mem_singleton] at he
          subst e
          norm_num [Long,Grid,Axial,Diag,OMA.S_oeis_a194701.segment]
        | succ n =>
          simp only [pattern,mem_union] at he
          rcases he with he|he
          · exact ih _ (by omega) _ he
          · exact free_long (ih _ (by omega)) ((added_false_iff _ _).mp he).1


  let WA (n:ℕ):ℤ := 6*((n/2:ℕ):ℤ)
  let WD (n:ℕ):ℤ := 6*(((n-1)/2:ℕ):ℤ)+4
  let EdgeBound (n:ℕ) (e:Segment):Prop :=
    (Axial e.1 e.2 → W e.1 ≤ WA n ∧ W e.2 ≤ WA n) ∧
    (Diag e.1 e.2 → W e.1 ≤ WD n ∧ W e.2 ≤ WD n)

  have WA_mono {n m:ℕ} (h:n ≤ m) : WA n ≤ WA m := by simp only [WA];omega
  have WD_mono {n m:ℕ} (h:n ≤ m) : WD n ≤ WD m := by simp only [WD];omega
  have WA_step (n:ℕ) (hn:0 < n) : WD n+2=WA (n+1) := by simp only [WA, WD];omega
  have WD_step (n:ℕ) : WA n+4=WD (n+1) := by simp only [WA, WD];omega

  have parent_W {old:Finset Segment} {n:ℕ} (hB:∀ e∈old,EdgeBound n e) {p q:Point}
      (hq:q∈neighbors old p) :
      (Axial q p → W p ≤ WA n) ∧ (Diag q p → W p ≤ WD n) := by
    obtain ⟨e,he,hend⟩ := neighbor_iff.mp hq
    obtain ⟨ha,hd⟩ := hB e he
    rcases hend with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1,h2] at ha hd
      exact ⟨fun h=>(ha ((ax_symm _ _).mp h)).1,
        fun h=>(hd ((diag_symm _ _).mp h)).1⟩
    · rw [h1,h2] at ha hd
      exact ⟨fun h=>(ha h).2,fun h=>(hd h).2⟩

  have edgeBound_diag_ext (n:ℕ) (p d:Point) (hd:DD d)
      (h1:W p ≤ WD n) (h2:W (extend p d 2) ≤ WD n) : EdgeBound n (fullSegment (p,d)) := by
    have he : Diag (fullSegment (p,d)).1 (fullSegment (p,d)).2 :=
      (seg_diag _ _).mpr (diag_ext p d hd)
    constructor
    · intro hax
      exact False.elim (ax_not_diag _ _ hax he)
    · intro _
      rcases seg_cases p (extend p d 2) with h|h
      · simpa [fullSegment,h] using And.intro h1 h2
      · simpa [fullSegment,h] using And.intro h2 h1

  have edgeBound_ax_ext (n:ℕ) (p d:Point) (hd:AD d)
      (h1:W p ≤ WA n) (h2:W (extend p d 2) ≤ WA n) : EdgeBound n (fullSegment (p,d)) := by
    have he : Axial (fullSegment (p,d)).1 (fullSegment (p,d)).2 :=
      (seg_ax _ _).mpr (axial_ext p d hd)
    constructor
    · intro _
      rcases seg_cases p (extend p d 2) with h|h
      · simpa [fullSegment,h] using And.intro h1 h2
      · simpa [fullSegment,h] using And.intro h2 h1
    · intro hd
      exact False.elim (ax_not_diag _ _ he hd)

  have bound_mono {n m:ℕ} {e:Segment} (hn:n ≤ m) (h:EdgeBound n e) : EdgeBound m e := by
    exact ⟨fun ha=>⟨(h.1 ha).1.trans (WA_mono hn),(h.1 ha).2.trans (WA_mono hn)⟩,
      fun hd=>⟨(h.2 hd).1.trans (WD_mono hn),(h.2 hd).2.trans (WD_mono hn)⟩⟩

  have pattern_bound : ∀ n:ℕ,∀ e∈pattern false n,EdgeBound n e := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro e he
      cases n with
      | zero => simp [pattern] at he
      | succ n =>
        cases n with
        | zero =>
          simp only [pattern,mem_singleton] at he
          subst e
          norm_num [EdgeBound,Axial,Diag,W,WA,WD,OMA.S_oeis_a194701.segment]
        | succ n =>
          simp only [pattern,mem_union] at he
          rcases he with he|he
          · exact bound_mono (by omega) (ih (n+1) (by omega) _ he)
          · have hf: e∈Free (pattern false (n+1)) := ((added_false_iff _ _).mp he).1
            obtain ⟨⟨p,d,hp,rfl⟩,_⟩ := (free_iff _ _).mp hf
            obtain ⟨hg,q,hq,h⟩ := parent_data (pattern_long (n+1)) hp
            have hW := parent_W (n:=n+1) (ih (n+1) (by omega)) hq
            rcases h with ha|hd
            · have hWp := hW.1 ha.1
              have ht := diag_w p d ha.2
              have hb := WD_step (n+1)
              exact edgeBound_diag_ext _ _ _ ha.2 (by omega) (by omega)
            · have hWp := hW.2 hd.1
              have ht := ax_w p d hd.2
              have hb := WA_step (n+1) (by omega)
              exact edgeBound_ax_ext _ _ _ hd.2 (by omega) (by omega)

  have bound_odd (t:ℕ) {e:Segment} (he:e∈pattern false (2*t+1)) :
      W e.1 ≤ 6*(t:ℤ)+4 ∧ W e.2 ≤ 6*(t:ℤ)+4 := by
    have hB := pattern_bound _ _ he
    have hL := pattern_long _ _ he
    rcases hL.2.2 with h|h
    · have hb := hB.1 h
      simp only [WA] at hb
      omega
    · have hb := hB.2 h
      simp only [WD] at hb
      omega
  have bound_even (t:ℕ) {e:Segment} (he:e∈pattern false (2*t+2)) :
      W e.1 ≤ 6*(t:ℤ)+6 ∧ W e.2 ≤ 6*(t:ℤ)+6 := by
    have hB := pattern_bound _ _ he
    have hL := pattern_long _ _ he
    rcases hL.2.2 with h|h
    · have hb := hB.1 h
      simp only [WA] at hb
      omega
    · have hb := hB.2 h
      simp only [WD] at hb
      omega


  have grid_no_interior (p:Point) (e:Segment) (hp:Grid p) (he:Long e) :
      inInterior p e=false := by
    unfold inInterior
    simp only [decide_eq_false_iff_not]
    intro h
    obtain ⟨hpa,hpb,ht,hx1,hx2,hy1,hy2⟩ := h
    obtain ⟨ha,hb,hor⟩ := he
    simp only [Grid] at hp ha hb
    have hdx : -2 ≤ e.2.1-e.1.1 ∧ e.2.1-e.1.1 ≤ 2 := by
      rcases hor with h|h <;> simp only [Axial,Diag] at h <;> omega
    have hdy : -2 ≤ e.2.2-e.1.2 ∧ e.2.2-e.1.2 ≤ 2 := by
      rcases hor with h|h <;> simp only [Axial,Diag] at h <;> omega
    have hx : p.1=e.1.1 ∨ p.1=e.2.1 := by
      rw [min_le_iff] at hx1
      rw [le_max_iff] at hx2
      omega
    have hy : p.2=e.1.2 ∨ p.2=e.2.2 := by
      rw [min_le_iff] at hy1
      rw [le_max_iff] at hy2
      omega
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact hpa (Prod.ext hx hy)
    · unfold turn at ht
      rw [hx,hy] at ht
      have hmul : (e.2.1-e.1.1)*(e.2.2-e.1.2)=0 := by simpa using ht
      rcases mul_eq_zero.mp hmul with hh|hh
      · exact hpb (Prod.ext (by omega) hy)
      · exact hpa (Prod.ext hx (by omega))
    · unfold turn at ht
      rw [hx,hy] at ht
      have hmul : (e.2.2-e.1.2)*(e.2.1-e.1.1)=0 := by simpa using ht
      rcases mul_eq_zero.mp hmul with hh|hh
      · exact hpb (Prod.ext hx (by omega))
      · exact hpa (Prod.ext (by omega) hy)
    · exact hpb (Prod.ext hx hy)

  have crosses_symm (e f:Segment) : crosses e f=crosses f e := by
    simp [crosses,and_comm]

  have axial_no_cross (e f:Segment) (he:Long e) (hf:Long f)
      (hax:Axial e.1 e.2) : crosses e f=false := by
    unfold crosses
    simp only [decide_eq_false_iff_not]
    intro h
    have hn:=mul_neg_iff.mp h.1
    obtain ⟨he1,he2,_⟩ := he
    obtain ⟨hf1,hf2,hf3⟩ := hf
    simp only [Grid] at he1 he2 hf1 hf2
    have hdx : -2 ≤ f.2.1-f.1.1 ∧ f.2.1-f.1.1 ≤ 2 := by
      rcases hf3 with h|h <;> simp only [Axial,Diag] at h <;> omega
    have hdy : -2 ≤ f.2.2-f.1.2 ∧ f.2.2-f.1.2 ≤ 2 := by
      rcases hf3 with h|h <;> simp only [Axial,Diag] at h <;> omega
    simp only [Axial] at hax
    rcases hax with ⟨hx,hy|hy⟩|⟨hy,hx|hx⟩ <;>
      rcases hn with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      unfold turn at h1 h2 <;> rw [hx,hy] at h1 h2 <;> simp only [zero_mul,mul_zero,zero_sub,sub_zero] at h1 h2 <;> omega

  have no_clash_of_grid (e f:Segment) (he:Long e) (hf:Long f)
      (hne:e ≠ f) (hc:crosses e f=false) : clashes e f=false := by
    unfold clashes
    simp [hne,hc,grid_no_interior e.1 f he.1 hf,grid_no_interior e.2 f he.2.1 hf,
      grid_no_interior f.1 e hf.1 he,grid_no_interior f.2 e hf.2.1 he]

  have full_NE (p:Point) : fullSegment (p,(1,1))=(p,extend p (1,1) 2) := by
    unfold fullSegment OMA.S_oeis_a194701.segment extend
    simp only [Prod.fst,Prod.snd,mul_one]
    simp

  have crossing_NE_high (p:Point) (hp:Grid p) (f:Segment) (hf:Long f)
      (hc:crosses (fullSegment (p,(1,1))) f=true) :
      W p < W f.1 ∧ W p < W f.2 := by
    have hlong := long_diag p (1,1) hp (by norm_num [DD])
    rcases hf.2.2 with ha|hd
    · rw [crosses_symm] at hc
      rw [axial_no_cross f _ hf hlong ha] at hc
      contradiction
    rw [full_NE] at hc
    have h : turn f.1 f.2 p * turn f.1 f.2 (extend p (1,1) 2) < 0 :=
      (of_decide_eq_true hc).2
    have hn := mul_neg_iff.mp h
    simp only [Diag] at hd
    rcases hd with ⟨hx|hx,hy|hy⟩ <;> rcases hn with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      simp only [turn, extend, W] at * <;>
      simp only [Prod.fst,Prod.snd,mul_one] at * <;>
      rw [hx,hy] at h1 h2 <;> omega


  have proposal_start {old:Finset Segment} {p d:Point} (hp:(p,d)∈proposals old) :
      ∃ e∈old,e.1=p ∨ e.2=p := by
    obtain ⟨_,q,hq,_⟩ := proposal_iff.mp hp
    obtain ⟨e,he,h|h⟩ := neighbor_iff.mp hq
    · exact ⟨e,he,Or.inl h.1⟩
    · exact ⟨e,he,Or.inr h.1⟩

  have start_bound {old:Finset Segment} {B:ℤ}
      (hB:∀e∈old,W e.1≤B ∧ W e.2≤B) {p d:Point} (hp:(p,d)∈proposals old) :
      W p≤B := by
    obtain ⟨e,he,h|h⟩ := proposal_start hp
    · exact h ▸ (hB e he).1
    · exact h ▸ (hB e he).2

  have free_bound {old:Finset Segment} {B:ℤ}
      (hB:∀e∈old,W e.1≤B ∧ W e.2≤B) {e:Segment} (he:e∈Free old) :
      W e.1≤B ∨ W e.2≤B := by
    obtain ⟨⟨p,d,hp,rfl⟩,_⟩ := (free_iff _ _).mp he
    have h := start_bound hB hp
    rcases seg_cases p (extend p d 2) with hs|hs
    · exact Or.inl (by simpa [fullSegment,hs] using h)
    · exact Or.inr (by simpa [fullSegment,hs] using h)

  have front_accept_ax {old:Finset Segment} {B:ℤ} (hL:∀e∈old,Long e)
      (hB:∀e∈old,W e.1≤B ∧ W e.2≤B) {p d:Point}
      (hp:(p,d)∈proposals old) (hd:AD d) (ht:B<W (extend p d 2)) :
      fullSegment (p,d)∈added false old := by
    have hg := (parent_data hL hp).1
    have he := long_ax p d hg hd
    have ha : Axial (fullSegment (p,d)).1 (fullSegment (p,d)).2 :=
      (seg_ax _ _).mpr (axial_ext p d hd)
    have hn : fullSegment (p,d)∉old := by
      intro hm
      have hb := hB _ hm
      rcases seg_cases p (extend p d 2) with hs|hs <;>
        simp only [fullSegment,hs,Prod.fst,Prod.snd] at hb <;> omega
    apply (added_false_iff _ _).mpr
    refine ⟨(free_iff _ _).mpr ⟨⟨p,d,hp,rfl⟩,?_⟩,?_⟩
    · intro f hf
      exact no_clash_of_grid _ _ he (hL f hf) (fun h=>hn (h ▸ hf))
        (axial_no_cross _ _ he (hL f hf) ha)
    · intro f hf hne
      exact no_clash_of_grid _ _ he (free_long hL hf) (Ne.symm hne)
        (axial_no_cross _ _ he (free_long hL hf) ha)

  have front_accept_NE {old:Finset Segment} {B:ℤ} (hL:∀e∈old,Long e)
      (hB:∀e∈old,W e.1≤B ∧ W e.2≤B) {p:Point}
      (hp:(p,(1,1))∈proposals old) (hW:W p=B) :
      fullSegment (p,(1,1))∈added false old := by
    have hg := (parent_data hL hp).1
    have he := long_diag p (1,1) hg (by norm_num [DD])
    have ht : B<W (extend p (1,1) 2) := by
      simp [W,extend] at *
      omega
    have hn : fullSegment (p,(1,1))∉old := by
      intro hm
      have hb := hB _ hm
      rw [full_NE] at hb
      exact (not_lt_of_ge hb.2) ht
    have noCross (f:Segment) (hf:Long f) (hb:W f.1≤B ∨ W f.2≤B) :
        crosses (fullSegment (p,(1,1))) f=false := by
      cases hc:crosses (fullSegment (p,(1,1))) f
      · rfl
      · have hh:=crossing_NE_high p hg f hf hc
        omega
    apply (added_false_iff _ _).mpr
    refine ⟨(free_iff _ _).mpr ⟨⟨p,(1,1),hp,rfl⟩,?_⟩,?_⟩
    · intro f hf
      exact no_clash_of_grid _ _ he (hL f hf) (fun h=>hn (h ▸ hf))
        (noCross f (hL f hf) (Or.inl (hB f hf).1))
    · intro f hf hne
      exact no_clash_of_grid _ _ he (free_long hL hf) (Ne.symm hne)
        (noCross f (free_long hL hf) (free_bound hB hf))

  have neighbor_grid {old:Finset Segment} (hL:∀e∈old,Long e)
      {p q:Point} (hq:q∈neighbors old p) : Grid p ∧ Grid q := by
    obtain ⟨e,he,h|h⟩ := neighbor_iff.mp hq
    · exact ⟨h.1 ▸ (hL e he).1,h.2 ▸ (hL e he).2.1⟩
    · exact ⟨h.1 ▸ (hL e he).2.1,h.2 ▸ (hL e he).1⟩

  have new_neighbor {old:Finset Segment} {B:ℤ} (hB:∀e∈old,W e.1≤B ∧ W e.2≤B)
      {y x:Point} (hy:B<W y) (hx:x∈neighbors (old∪added false old) y) :
      ∃ d:Point,(x,d)∈proposals old ∧ y=extend x d 2 ∧
        fullSegment (x,d)∈added false old ∧ W x≤B := by
    obtain ⟨e,he,hend⟩ := neighbor_iff.mp hx
    have hm:e∈added false old := by
      rcases mem_union.mp he with h|h
      · have hb:=hB e h
        rcases hend with h|h <;> rw [h.1] at hb <;> omega
      · exact h
    obtain ⟨⟨p,d,hp,hs⟩,_⟩ := (free_iff _ _).mp ((added_false_iff _ _).mp hm).1
    have hmfull : fullSegment (p,d)∈added false old := hs.symm ▸ hm
    have hW := start_bound hB hp
    have hpne:p≠y := fun h=>by rw [h] at hW;omega
    rcases seg_cases p (extend p d 2) with h|h <;>
      simp only [fullSegment,h] at hs <;> subst e <;>
      simp only [Prod.fst,Prod.snd] at hend
    · rcases hend with h|h
      · exact False.elim (hpne h.1)
      · obtain ⟨h1,h2⟩:=h
        subst x
        exact ⟨d,hp,h1.symm,hmfull,hW⟩
    · rcases hend with h|h
      · obtain ⟨h1,h2⟩:=h
        subst x
        exact ⟨d,hp,h1.symm,hmfull,hW⟩
      · exact False.elim (hpne h.1)


  have neighbor_odd (t:ℕ) {y x:Point} (hy:W y=6*(t:ℤ)+4)
      (hx:x∈neighbors (pattern false (2*t+1)) y) :
      y.1-x.1=2 ∧ y.2-x.2=2 := by
    cases t with
    | zero =>
      norm_num at hy
      obtain ⟨e,he,hend⟩ := neighbor_iff.mp hx
      norm_num [pattern,OMA.S_oeis_a194701.segment] at he
      subst e
      rcases hend with h|h
      · rcases h with ⟨h1,h2⟩
        simp at h1 h2
        subst y;subst x
        norm_num [W] at hy
      · rcases h with ⟨h1,h2⟩
        simp at h1 h2
        subst y;subst x
        norm_num
    | succ t =>
      have hx' : x∈neighbors (pattern false (2*t+2)∪added false (pattern false (2*t+2))) y := by
        convert hx using 2 <;> (first | omega | rfl)
      obtain ⟨d,hp,hye,hm,hW⟩ := new_neighbor (B:=6*(t:ℤ)+6)
        (fun e he=>bound_even t he) (by omega) hx'
      obtain ⟨hg,q,hq,h⟩ := parent_data (pattern_long _) hp
      rcases h with h|h
      · obtain ⟨_,hd⟩:=h
        simp only [DD] at hd
        simp only [W,hye,extend,Prod.fst,Prod.snd] at hy hW ⊢
        omega
      · have hb:=ax_w x d h.2
        rw [← hye] at hb
        omega

  have odd_proposals (t:ℕ) {p:Point} (hp:W p=6*(t:ℤ)+4)
      (he:(neighbors (pattern false (2*t+1)) p).card=1) :
      (p,(1,0))∈proposals (pattern false (2*t+1)) ∧
      (p,(0,1))∈proposals (pattern false (2*t+1)) := by
    obtain ⟨q,hq⟩ := card_pos.mp (by omega:0<(neighbors (pattern false (2*t+1)) p).card)
    have hb:=neighbor_odd t hp hq
    constructor <;> apply proposal_iff.mpr <;> refine ⟨he,q,hq,?_⟩ <;>
      simp [hb.1,hb.2,sign_two,branchDirections]

  have odd_accept (t:ℕ) {p:Point} (hp:W p=6*(t:ℤ)+4)
      (he:(neighbors (pattern false (2*t+1)) p).card=1) :
      fullSegment (p,(1,0))∈added false (pattern false (2*t+1)) ∧
      fullSegment (p,(0,1))∈added false (pattern false (2*t+1)) := by
    have hh:=odd_proposals t hp he
    constructor
    · apply front_accept_ax (B:=6*(t:ℤ)+4) (pattern_long _) (fun e he=>bound_odd t he)
        hh.1 (by norm_num [AD])
      simp [W,extend] at hp ⊢
      omega
    · apply front_accept_ax (B:=6*(t:ℤ)+4) (pattern_long _) (fun e he=>bound_odd t he)
        hh.2 (by norm_num [AD])
      simp [W,extend] at hp ⊢
      omega

  have even_neighbor (t:ℕ) {y x:Point} (hy:W y=6*(t:ℤ)+6) :
      x∈neighbors (pattern false (2*t+2)) y ↔
      (x=(y.1-2,y.2) ∨ x=(y.1,y.2-2)) ∧
        (neighbors (pattern false (2*t+1)) x).card=1 := by
    constructor
    · intro hx
      have hx' : x∈neighbors (pattern false (2*t+1)∪added false (pattern false (2*t+1))) y := hx
      obtain ⟨d,hp,hye,hm,hW⟩ := new_neighbor (B:=6*(t:ℤ)+4)
        (fun e he=>bound_odd t he) (by omega) hx'
      refine ⟨?_,(proposal_iff.mp hp).1⟩
      obtain ⟨hg,q,hq,h⟩ := parent_data (pattern_long _) hp
      rcases h with h|h
      · have hb := (parent_W (n:=2*t+1) (pattern_bound _) hq).1 h.1
        have hh:=diag_w x d h.2
        rw [← hye] at hh
        simp only [WA] at hb
        omega
      · have hd:=h.2
        simp only [AD] at hd
        rw [hye] at hy ⊢
        simp only [extend,W,Prod.fst,Prod.snd] at hy hW ⊢
        rcases hd with ⟨hd1,hd2|hd2⟩|⟨hd2,hd1|hd1⟩
        · right;apply Prod.ext <;> simp <;> omega
        · omega
        · left;apply Prod.ext <;> simp <;> omega
        · omega
    · rintro ⟨hx,he⟩
      have hW:W x=6*(t:ℤ)+4 := by
        rcases hx with h|h <;> rw [h] <;> simp only [W,Prod.fst,Prod.snd] at hy ⊢ <;> omega
      have hh:=odd_accept t hW he
      apply neighbor_iff.mpr
      rcases hx with h|h
      · have ht : extend x (1,0) 2=y := by rw [h];apply Prod.ext <;> simp [extend]
        refine ⟨fullSegment (x,(1,0)),mem_union.mpr (Or.inr hh.1),?_⟩
        simp only [fullSegment,ht]
        rcases seg_cases x y with hs|hs <;> simp [hs]
      · have ht : extend x (0,1) 2=y := by rw [h];apply Prod.ext <;> simp [extend]
        refine ⟨fullSegment (x,(0,1)),mem_union.mpr (Or.inr hh.2),?_⟩
        simp only [fullSegment,ht]
        rcases seg_cases x y with hs|hs <;> simp [hs]

  have even_accept (t:ℕ) {p:Point} (hp:W p=6*(t:ℤ)+6)
      (he:(neighbors (pattern false (2*t+2)) p).card=1) :
      fullSegment (p,(1,1))∈added false (pattern false (2*t+2)) := by
    obtain ⟨q,hq⟩ := card_pos.mp (by omega:0<(neighbors (pattern false (2*t+2)) p).card)
    have hb:=(even_neighbor t hp).mp hq
    apply front_accept_NE (B:=6*(t:ℤ)+6) (pattern_long _) (fun e he=>bound_even t he) ?_ hp
    apply proposal_iff.mpr
    refine ⟨he,q,hq,?_⟩
    rcases hb.1 with h|h
    · have hx:p.1-q.1=2 := by rw [h];simp
      have hy:p.2-q.2=0 := by rw [h];simp
      simp [hx,hy,sign_two,sign_zero,branchDirections]
    · have hx:p.1-q.1=0 := by rw [h];simp
      have hy:p.2-q.2=2 := by rw [h];simp
      simp [hx,hy,sign_two,sign_zero,branchDirections]

  have odd_next_neighbor (t:ℕ) {y x:Point} (hy:W y=6*(t:ℤ)+10) :
      x∈neighbors (pattern false (2*t+3)) y ↔
      x=(y.1-2,y.2-2) ∧ (neighbors (pattern false (2*t+2)) x).card=1 := by
    constructor
    · intro hx
      have h1:W y=6*((t+1:ℕ):ℤ)+4 := by omega
      have h2:x∈neighbors (pattern false (2*(t+1)+1)) y := by convert hx using 3 <;> omega
      have hd:=neighbor_odd (t+1) h1 h2
      have hx' : x∈neighbors (pattern false (2*t+2)∪added false (pattern false (2*t+2))) y := hx
      obtain ⟨d,hp,hye,hm,hW⟩ := new_neighbor (B:=6*(t:ℤ)+6)
        (fun e he=>bound_even t he) (by omega) hx'
      exact ⟨Prod.ext (by simp;omega) (by simp;omega),(proposal_iff.mp hp).1⟩
    · rintro ⟨hx,he⟩
      have hW:W x=6*(t:ℤ)+6 := by
        rw [hx];simp only [W,Prod.fst,Prod.snd] at hy ⊢;omega
      have hh:=even_accept t hW he
      have ht : extend x (1,1) 2=y := by rw [hx];apply Prod.ext <;> simp [extend]
      apply neighbor_iff.mpr
      refine ⟨fullSegment (x,(1,1)),mem_union.mpr (Or.inr hh),?_⟩
      simp [full_NE,ht]


  have even_exposed (t:ℕ) {y:Point} (hy:W y=6*(t:ℤ)+6) :
      (neighbors (pattern false (2*t+2)) y).card=1 ↔
        ((neighbors (pattern false (2*t+1)) (y.1-2,y.2)).card=1 ∧
         (neighbors (pattern false (2*t+1)) (y.1,y.2-2)).card≠1) ∨
        ((neighbors (pattern false (2*t+1)) (y.1-2,y.2)).card≠1 ∧
         (neighbors (pattern false (2*t+1)) (y.1,y.2-2)).card=1) := by
    let a:Point := (y.1-2,y.2)
    let b:Point := (y.1,y.2-2)
    let E:Point→Prop := fun x=>(neighbors (pattern false (2*t+1)) x).card=1
    have hab:a≠b := by
      intro h
      have h1:=congrArg Prod.fst h
      dsimp [a,b] at h1
      omega
    have h : neighbors (pattern false (2*t+2)) y=({a,b}:Finset Point).filter E := by
      ext x
      simp [even_neighbor t hy,a,b,E]
    change (neighbors (pattern false (2*t+2)) y).card=1 ↔
      (E a ∧ ¬E b) ∨ (¬E a ∧ E b)
    rw [h]
    by_cases ha:E a <;> by_cases hb:E b <;> simp [ha,hb,hab,Finset.filter_insert,Finset.filter_singleton]

  have odd_next_exposed (t:ℕ) {y:Point} (hy:W y=6*(t:ℤ)+10) :
      (neighbors (pattern false (2*t+3)) y).card=1 ↔
        (neighbors (pattern false (2*t+2)) (y.1-2,y.2-2)).card=1 := by
    let a:Point := (y.1-2,y.2-2)
    let E:Point→Prop := fun x=>(neighbors (pattern false (2*t+2)) x).card=1
    have h : neighbors (pattern false (2*t+3)) y=({a}:Finset Point).filter E := by
      ext x
      simp [odd_next_neighbor t hy,a,E]
    change (neighbors (pattern false (2*t+3)) y).card=1 ↔ E a
    rw [h]
    by_cases ha:E a <;> simp [ha,Finset.filter_singleton]

  let P (t:ℕ) (i:ℤ) : Point := (2+2*(t:ℤ)+2*i,2+4*(t:ℤ)-2*i)
  let E (t:ℕ) (i:ℤ) : Prop := (neighbors (pattern false (2*t+1)) (P t i)).card=1
  let parity (t:ℕ) (i:ℤ) : ℕ := if 0 ≤ i then t.choose i.toNat %2 else 0

  have P_W (t:ℕ) (i:ℤ) : W (P t i)=6*(t:ℤ)+4 := by simp [P,W];ring

  have E_succ (t:ℕ) (i:ℤ) :
      E (t+1) i ↔ (E t (i-1) ∧ ¬E t i) ∨ (¬E t (i-1) ∧ E t i) := by
    have hW:=P_W (t+1) i
    have hn:=odd_next_exposed t (y:=P (t+1) i) (by omega)
    let q:Point := ((P (t+1) i).1-2,(P (t+1) i).2-2)
    have hq : W q=6*(t:ℤ)+6 := by
      dsimp [q,W] at *
      omega
    have hs1 : (q.1-2,q.2)=P t (i-1) := by
      apply Prod.ext <;> simp [q,P] <;> ring
    have hs2 : (q.1,q.2-2)=P t i := by
      apply Prod.ext <;> simp [q,P] <;> ring
    simp only [E]
    have h : (2*(t+1)+1:ℕ)=2*t+3 := by omega
    rw [h,hn]
    change (neighbors (pattern false (2*t+2)) q).card=1 ↔ _
    rw [even_exposed t hq,hs1,hs2]

  have parity_succ (t:ℕ) (i:ℤ) :
      parity (t+1) i=(parity t (i-1)+parity t i)%2 := by
    simp only [parity]
    by_cases hi:i<0
    · simp only [if_neg (show ¬ 0 ≤ i by omega),if_neg (show ¬ 0 ≤ i-1 by omega)]
    by_cases hz:i=0
    · subst i; simp
    have hpos : 0 < i := by omega
    have h1:0 ≤ i := by omega
    have h2:0 ≤ i-1 := by omega
    have hn : i.toNat=(i-1).toNat+1 := by omega
    simp only [h1,h2,if_true,hn,Nat.choose_succ_succ]
    rw [Nat.add_mod]

  have parity_lt (t:ℕ) (i:ℤ) : parity t i<2 := by
    simp only [parity]
    split
    · exact Nat.mod_lt _ (by decide)
    · decide

  have E_parity (t:ℕ) (i:ℤ) : E t i ↔ parity t i=1 := by
    induction t generalizing i with
    | zero =>
      simp only [E, parity]
      have hP : P 0 i=(2+2*i,2-2*i) := by simp [P]
      have hE : (neighbors (pattern false (2*0+1)) (P 0 i)).card=1 ↔ i=0 := by
        constructor
        · intro he
          obtain ⟨x,hx⟩:=card_pos.mp (by omega:0<(neighbors (pattern false (2*0+1)) (P 0 i)).card)
          obtain ⟨e,he,hend⟩:=neighbor_iff.mp hx
          norm_num [pattern,OMA.S_oeis_a194701.segment] at he
          subst e
          rcases hend with h|h
          · have h1:=congrArg Prod.fst h.1
            have h2:=congrArg Prod.snd h.1
            simp [hP] at h1 h2
            omega
          · have h1:=congrArg Prod.fst h.1
            simp [hP] at h1
            omega
        · rintro rfl
          decide
      rw [hE]
      by_cases h:i=0
      · simp [h]
      · by_cases hi:0 ≤ i
        · have hn : i.toNat>0 := by omega
          simp [h,hi,Nat.choose_eq_zero_of_lt hn]
        · simp [h,hi]
    | succ t ih =>
      rw [E_succ,ih,ih,parity_succ]
      have ha:=parity_lt t (i-1)
      have hb:=parity_lt t i
      omega



  have all_odd_choose (k i:ℕ) (hi:i<2^k) : (2^k-1).choose i%2=1 := by
    letI : Fact (Nat.Prime 2) := ⟨by decide⟩
    induction k generalizing i with
    | zero =>
      norm_num at hi
      have h:i=0 := by omega
      simp [h]
    | succ k ih =>
      have hp:=Nat.two_pow_pos k
      have hd : (2^(k+1)-1)/2=2^k-1 := by rw [pow_succ];omega
      have hm : (2^(k+1)-1)%2=1 := by rw [pow_succ];omega
      have hic : i/2<2^k := by rw [pow_succ] at hi;omega
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=2^(k+1)-1) (k:=i) (p:=2)
      change (2^(k+1)-1).choose i%2 =
        (((2^(k+1)-1)%2).choose (i%2) * ((2^(k+1)-1)/2).choose (i/2))%2 at h
      rw [hm,hd] at h
      have h1 : (1:ℕ).choose (i%2)=1 := by
        have hi':i%2=0∨i%2=1 := by omega
        rcases hi' with hi'|hi' <;> simp [hi']
      rw [h1,one_mul,ih _ hic] at h
      exact h

  have full_E (p:Point) : fullSegment (p,(1,0))=(p,extend p (1,0) 2) := by
    unfold fullSegment OMA.S_oeis_a194701.segment extend
    simp only [Prod.fst,Prod.snd,mul_one,mul_zero,add_zero]
    simp

  have count_added (n:ℕ) :
      count false (n+2)=(added false (pattern false (n+1))).card := by
    have hdis : Disjoint (pattern false (n+1)) (added false (pattern false (n+1))) := by
      apply Finset.disjoint_left.mpr
      intro e he hm
      have h := ((free_iff _ _).mp ((added_false_iff _ _).mp hm).1).2 e he
      simp [clashes] at h
    unfold count
    have hn : n+2-1=n+1 := by omega
    rw [hn]
    change ((pattern false (n+1))∪added false (pattern false (n+1))).card -
      (pattern false (n+1)).card = _
    rw [card_union_of_disjoint hdis]
    omega

  have dyadic_lower (k:ℕ) : 2^k≤count false (2*(2^k-1)+2) := by
    let t:ℕ:=2^k-1
    let f:ℕ→Segment:=fun i=>fullSegment (P t (i:ℤ),(1,0))
    have hsub : (range (2^k)).image f ⊆ added false (pattern false (2*t+1)) := by
      intro e he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      have hE : E t (i:ℤ) := by
        apply (E_parity t (i:ℤ)).mpr
        have h := all_odd_choose k i (mem_range.mp hi)
        simpa [parity,t] using h
      exact (odd_accept t (P_W _ _) hE).1
    have hinj : Function.Injective f := by
      intro i j h
      have hp:=congrArg (fun e:Segment=>e.1.1) h
      simp [f,full_E,P] at hp
      omega
    have hc:=card_le_card hsub
    rw [card_image_of_injective _ hinj,card_range] at hc
    have hcount := count_added (2*t)
    exact hcount.symm ▸ hc

  have even_count_unbounded (M:ℕ) : ∃ t:ℕ, M<count false (2*t+2) := by
    refine ⟨2^M-1,?_⟩
    exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (dyadic_lower M)

  exact even_count_unbounded

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a194701.main := by
  intro h1 h2
  have heq (t:ℕ) : count true (2*t+2)=count false (2*t+2) := by
    let F : Segment → Prop := fun e =>
      e.1.1 % 2 = 0 ∧ e.1.2 % 2 = 0 ∧ e.2.1 % 2 = 0 ∧ e.2.2 % 2 = 0
    have hf1 : (pattern true (2*t+2)).filter F=pattern false (2*t+2) := h1 _
    have hf2 : (pattern true (2*t+1)).filter F=pattern false (2*t+1) := h1 _
    have ha : ((pattern true (2*t+2)).filter (fun e => ¬ F e)).card =
        ((pattern true (2*t+1)).filter (fun e => ¬ F e)).card := h2 t
    have hA := Finset.card_filter_add_card_filter_not (s:=pattern true (2*t+2)) F
    have hB := Finset.card_filter_add_card_filter_not (s:=pattern true (2*t+1)) F
    rw [hf1] at hA
    rw [hf2] at hB
    unfold count
    rw [show (2*t+2:ℕ)-1=2*t+1 by omega]
    omega
  apply Set.infinite_of_not_bddAbove
  intro h
  obtain ⟨M,hM⟩ := h
  obtain ⟨t,ht⟩ := unbounded_axial_frontier M
  have hm : count false (2*t+2) ∈ Set.range (count true) ∩ Set.range (count false) :=
    ⟨⟨2*t+2, heq t⟩,⟨2*t+2,rfl⟩⟩
  exact (not_lt_of_ge (hM hm)) ht

end OMA.R_oeis_a194701_R1
