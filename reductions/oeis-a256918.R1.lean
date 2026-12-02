import OMAStatements.S_oeis_a256918

-- Credit: @chenran818
-- If d is still unsaturated and p has not occurred as a prime factor,
-- each previously visited multiple of d permits the choice p*d. Thus
-- all successors of those multiples are distinct integers at most p*d.
-- A strict excess of multiples over p*d certifies saturation.
-- This replaces the color-recurrence question by two independent
-- asymptotic vertex-distribution questions. All prime colors and the
-- colors 1..10 are handled unconditionally.

namespace OMA.R_oeis_a256918_R1
open OMA.S_oeis_a256918

/-- Liminf of smallest fresh prime / prefix length is zero. -/
def H1 : Prop :=
  ∀ s : ℕ → ℕ, IsA257218 s →
    ∀ C B : ℕ, ∃ N p : ℕ, B ≤ N ∧ p.Prime ∧ C*p < N ∧
      ∀ i ∈ Finset.Icc 1 N, ¬ p ∣ s i

/-- Positive lower density of multiples of any occurring composite color above ten. -/
def H2 : Prop :=
  ∀ s : ℕ → ℕ, IsA257218 s →
    ∀ d : ℕ, 10 < d → ¬ d.Prime → (∃ n, 1 ≤ n ∧ g s n = d) →
      ∃ C B : ℕ, 0 < C ∧ ∀ N : ℕ, B ≤ N →
        N ≤ C * ((Finset.Icc 1 N).filter (fun i => d ∣ s i)).card

open Finset
lemma s_pos {s:ℕ→ℕ} (hs:IsA257218 s) {n:ℕ} (hn:1 ≤ n) : 0 < s n := by
  by_cases h:n=1
  · simp [h,hs.1]
  · exact (hs.2 n (by omega)).1.1

lemma s_ne {s:ℕ→ℕ} (hs:IsA257218 s) {i j:ℕ} (hi:1 ≤ i) (hij:i < j) : s i ≠ s j := by
  exact (hs.2 j (by omega)).1.2.1 i (mem_Icc.mpr ⟨hi,by omega⟩)

lemma count_mono {s:ℕ→ℕ} {n m d:ℕ} (hn:n ≤ m) : gcdCount s n d ≤ gcdCount s m d := by
  unfold gcdCount
  apply card_le_card
  intro i hi
  simp only [mem_filter,mem_Icc] at hi ⊢
  omega

lemma g_pos {s:ℕ→ℕ} (hs:IsA257218 s) {n:ℕ} (hn:1 ≤ n) : 0 < g s n := by
  unfold g
  exact Nat.gcd_pos_of_pos_left _ (s_pos hs hn)

lemma g_admissible {s:ℕ→ℕ} (hs:IsA257218 s) {n:ℕ} (hn:1 ≤ n) :
    gcdCount s (n+1) (g s n) < 2 := by
  have h:Admissible s (n+1) (s (n+1)) := (hs.2 (n+1) (by omega)).1
  simpa [Admissible,g] using h.2.2

lemma color_visited {s:ℕ→ℕ} (hs:IsA257218 s) {n d:ℕ} (hn:1 ≤ n) (hd:g s n=d) :
    ∃ i∈Icc 1 (n+1),s i=d := by
  by_cases huv:∃ i∈Icc 1 n,s i=d
  · obtain ⟨i,hi,h⟩:=huv
    exact ⟨i,mem_Icc.mpr ⟨(mem_Icc.mp hi).1,by have :=(mem_Icc.mp hi).2;omega⟩,h⟩
  have hpos:0 < d := hd ▸ g_pos hs hn
  have hdl : d ∣ s n := hd ▸ Nat.gcd_dvd_left (s n) (s (n+1))
  have hdr : d ∣ s (n+1) := hd ▸ Nat.gcd_dvd_right (s n) (s (n+1))
  have had:Admissible s (n+1) d := by
    refine ⟨hpos,?_,?_⟩
    · intro i hi he
      exact huv ⟨i,by simpa using hi,he⟩
    · rw [Nat.add_sub_cancel,Nat.gcd_eq_right hdl,←hd]
      exact g_admissible hs hn
  have hle:s (n+1) ≤ d := (hs.2 (n+1) (by omega)).2 had
  have hge := Nat.le_of_dvd (s_pos hs (by omega : 1 ≤ n+1)) hdr
  exact ⟨n+1,mem_Icc.mpr ⟨by omega,le_rfl⟩,by omega⟩

lemma own_color_not_saturated {s:ℕ→ℕ} (hs:IsA257218 s) {k:ℕ} (hk:1 ≤ k) :
    gcdCount s (k+1) (s k) < 2 := by
  unfold gcdCount
  have hsub : ((Icc 2 (k+1-1)).filter fun i=>Nat.gcd (s (i-1)) (s i)=s k) ⊆ {k} := by
    intro i hi
    simp only [mem_filter,mem_Icc] at hi
    simp only [mem_singleton]
    by_contra! h
    have hlt:i < k := by omega
    have hg:g s (i-1)=s k := by
      unfold g
      rw [show i-1+1=i by omega]
      exact hi.2
    obtain ⟨j,hj,he⟩ := color_visited hs (by omega : 1 ≤ i-1) hg
    have hj' := mem_Icc.mp hj
    exact s_ne hs hj'.1 (by omega : j < k) he
  have h:=card_le_card hsub
  simp only [card_singleton] at h
  omega

lemma unused_candidate_bounds {s:ℕ→ℕ} (hs:IsA257218 s) {d y n:ℕ}
    (hn:1 ≤ n) (hy:0 < y) (hNot:∀ i,1 ≤ i → s i ≠ y)
    (hd:Nat.gcd (s n) y=d) (hcnt:gcdCount s (n+1) d < 2) : s (n+1) ≤ y := by
  apply (hs.2 (n+1) (by omega)).2
  refine ⟨hy,fun i hi=>hNot i (mem_Icc.mp hi).1,?_⟩
  simpa [hd] using hcnt

lemma bounded_vertices_finite {s:ℕ→ℕ} (hs:IsA257218 s) (y:ℕ) :
    {n:ℕ | 1 ≤ n ∧ s n ≤ y}.Finite := by
  apply Set.Finite.of_injOn (f:=s) (t:=Set.Icc 1 y)
  · intro i hi
    exact ⟨s_pos hs hi.1,hi.2⟩
  · intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (s_ne hs hi.1 h he).elim
    · exact h
    · exact (s_ne hs hj.1 h he.symm).elim
  · exact Set.finite_Icc 1 y

lemma unused_color_obstruction {s:ℕ→ℕ} (hs:IsA257218 s) {d y:ℕ}
    (hy:0 < y) (hNot:∀ i,1 ≤ i → s i ≠ y)
    (hcnt:∀ n,1 ≤ n → gcdCount s (n+1) d < 2) :
    {n:ℕ | 1 ≤ n ∧ Nat.gcd (s n) y=d}.Finite := by
  have hfin:=bounded_vertices_finite hs y
  apply (hfin.preimage (f:=fun n:ℕ=>n+1) (show Set.InjOn (fun n:ℕ=>n+1) _ from fun a _ b _ h=>by change a+1=b+1 at h;omega)).subset
  intro n hn
  change 1 ≤ n ∧ Nat.gcd (s n) y=d at hn
  change 1 ≤ n+1 ∧ s (n+1) ≤ y
  exact ⟨by omega,unused_candidate_bounds hs hn.1 hy hNot hn.2 (hcnt n hn.1)⟩


lemma fresh_prime_step {s:ℕ→ℕ} (hs:IsA257218 s) {n p:ℕ} (hn:1 ≤ n)
    (hp:p.Prime) (hnew:∀ i∈Icc 1 n,¬ p ∣ s i) (hnext:p ∣ s (n+1)) :
    s (n+1)=p*g s n := by
  have hc:p.Coprime (s n) := hp.coprime_iff_not_dvd.mpr (hnew n (mem_Icc.mpr ⟨hn,le_rfl⟩))
  have hd:g s n ∣ s n := Nat.gcd_dvd_left _ _
  have hd' : g s n ∣ s (n+1) := Nat.gcd_dvd_right _ _
  have hcd:p.Coprime (g s n) := hc.coprime_dvd_right hd
  have hmul : p*g s n ∣ s (n+1) := hcd.mul_dvd_of_dvd_of_dvd hnext hd'
  have hg : Nat.gcd (s n) (p*g s n)=g s n := by
    rw [Nat.gcd_comm,Nat.gcd_mul_of_coprime_of_dvd hc hd]
  have had : Admissible s (n+1) (p*g s n) := by
    refine ⟨Nat.mul_pos hp.pos (g_pos hs hn),?_,?_⟩
    · intro i hi he
      have hpdiv:p ∣ s i := he.symm ▸ dvd_mul_right p (g s n)
      exact hnew i (by simpa using hi) hpdiv
    · simpa [hg] using g_admissible hs hn
  have h1:s (n+1) ≤ p*g s n := (hs.2 (n+1) (by omega)).2 had
  exact le_antisymm h1 (Nat.le_of_dvd (s_pos hs (by omega)) hmul)

lemma fresh_prime_order {s:ℕ→ℕ} (hs:IsA257218 s) {n p q:ℕ} (hn:1 ≤ n)
    (hp:p.Prime) (hq:q.Prime) (hnewp:∀ i∈Icc 1 n,¬ p ∣ s i) (hnewq:∀ i∈Icc 1 n,¬ q ∣ s i)
    (hnext:p ∣ s (n+1)) : p ≤ q := by
  have h := fresh_prime_step hs hn hp hnewp hnext
  have hc:q.Coprime (s n) := hq.coprime_iff_not_dvd.mpr (hnewq n (mem_Icc.mpr ⟨hn,le_rfl⟩))
  have hg : Nat.gcd (s n) (q*g s n)=g s n := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_mul_of_coprime_of_dvd hc (show g s n ∣ s n from Nat.gcd_dvd_left _ _)
  have had : Admissible s (n+1) (q*g s n) := by
    refine ⟨Nat.mul_pos hq.pos (g_pos hs hn),?_,?_⟩
    · intro i hi he
      have hqdiv:q ∣ s i := he.symm ▸ dvd_mul_right q (g s n)
      exact hnewq i (by simpa using hi) hqdiv
    · simpa [hg] using g_admissible hs hn
  have hle:s (n+1) ≤ q*g s n := (hs.2 (n+1) (by omega)).2 had
  rw [h] at hle
  exact Nat.le_of_mul_le_mul_right hle (g_pos hs hn)


lemma no_repeat_count {s:ℕ→ℕ} {n:ℕ} (hn:1 ≤ n)
    (h:∀ m,1 ≤ m → m ≠ n → g s m ≠ g s n) (k:ℕ) :
    gcdCount s k (g s n) < 2 := by
  unfold gcdCount
  have hs : ((Icc 2 (k-1)).filter fun i=>Nat.gcd (s (i-1)) (s i)=g s n) ⊆ {n+1} := by
    intro i hi
    simp only [mem_filter,mem_Icc] at hi
    simp only [mem_singleton]
    have he:g s (i-1)=g s n := by unfold g;rw [show i-1+1=i by omega];exact hi.2
    by_contra! hne
    exact h (i-1) (by omega) (by omega) he
  have hc:=card_le_card hs
  simp only [card_singleton] at hc
  omega

lemma fresh_prime_bound {s:ℕ→ℕ} (hs:IsA257218 s) {N p d:ℕ}
    (hp:p.Prime) (hd:0 < d) (hnew:∀ i∈Icc 1 N,¬ p ∣ s i)
    (hcnt:∀ i∈Icc 1 N,gcdCount s (i+1) d < 2) :
    ((Icc 1 N).filter fun i=>d∣s i).card ≤ p*d := by
  let S := (Icc 1 N).filter (fun i=>d ∣ s i)
  let F : ℕ→ℕ := fun i=>s (i+1)
  have hinj : Set.InjOn F (S:Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (s_ne hs (by omega : 1 ≤ i+1) (by omega : i+1 < j+1) he).elim
    · exact h
    · exact (s_ne hs (by omega : 1 ≤ j+1) (by omega : j+1 < i+1) he.symm).elim
  have hsub:S.image F⊆Icc 1 (p*d) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hv
    have hh:=mem_filter.mp hi
    have hi':i∈Icc 1 N := hh.1
    have hi1 := (mem_Icc.mp hi').1
    have hiN := (mem_Icc.mp hi').2
    have hc : p.Coprime (s i) := hp.coprime_iff_not_dvd.mpr (hnew i hi')
    have hg:Nat.gcd (s i) (p*d)=d := by rw [Nat.gcd_comm,Nat.gcd_mul_of_coprime_of_dvd hc hh.2]
    have had:Admissible s (i+1) (p*d) := by
      refine ⟨Nat.mul_pos hp.pos hd,?_,?_⟩
      · intro j hj he
        have hdiv:p∣s j := he.symm ▸ dvd_mul_right p d
        apply hnew j _ hdiv
        have hj' := mem_Icc.mp hj
        exact mem_Icc.mpr ⟨hj'.1,by omega⟩
      · simpa [hg] using hcnt i hi'
    exact mem_Icc.mpr ⟨s_pos hs (by omega), (hs.2 (i+1) (by omega)).2 had⟩
  have h:=card_le_card hsub
  rw [card_image_iff.mpr hinj,Nat.card_Icc] at h
  have hpos:=Nat.mul_pos hp.pos hd
  simpa [S] using h

lemma overload_repeats {s:ℕ→ℕ} (hs:IsA257218 s) {n N p:ℕ}
    (hn:1 ≤ n) (hp:p.Prime) (hnew:∀ i∈Icc 1 N,¬ p∣s i)
    (hbig:p*g s n < ((Icc 1 N).filter fun i=>g s n∣s i).card) :
    ∃ m,1 ≤ m ∧ m ≠ n ∧ g s m=g s n := by
  by_contra! h
  have hb:=fresh_prime_bound hs hp (g_pos hs hn) hnew
    (fun i hi=>no_repeat_count hn h (i+1))
  omega

lemma admissible_congr {s a:ℕ→ℕ} {n:ℕ} (hn:2 ≤ n)
    (h:∀ i,1 ≤ i → i < n → s i=a i) (y:ℕ) :
    Admissible s n y ↔ Admissible a n y := by
  have hc (d:ℕ) : gcdCount s n d=gcdCount a n d := by
    unfold gcdCount
    congr 1
    apply filter_congr
    intro i hi
    have hI:=mem_Icc.mp hi
    rw [h (i-1) (by omega) (by omega),h i (by omega) (by omega)]
  unfold Admissible
  rw [h (n-1) (by omega) (by omega),hc]
  constructor <;> rintro ⟨hp,hv,hc⟩ <;> refine ⟨hp,?_,hc⟩
  · intro i hi
    rw [←h i (mem_Icc.mp hi).1 (by have :=(mem_Icc.mp hi).2;omega)]
    exact hv i hi
  · intro i hi
    rw [h i (mem_Icc.mp hi).1 (by have :=(mem_Icc.mp hi).2;omega)]
    exact hv i hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prefix_certificate :
  let prefixList : List ℕ := [0, 1, 2, 3, 6, 4, 8, 10, 5, 15, 9, 18, 12, 16, 24, 30, 20, 40, 32, 48, 36, 27, 54, 72, 60, 45, 75, 25, 50, 70, 7, 14, 28, 42, 21, 63, 126, 84, 56, 112, 64, 96, 120, 80, 100, 150, 90, 108, 81, 162, 216]
  let sample (n:ℕ) : ℕ := prefixList[n]?.getD 0
  (∀ n:Fin 51, 2 ≤ n.val → Admissible sample n.val (sample n.val) ∧
      (∀ y:Fin (sample n.val), ¬ Admissible sample n.val y.val)) ∧
  (∀ d:Fin 11, 1 ≤ d.val →
    ∃ i j:Fin 50, 1 ≤ i.val ∧ 1 ≤ j.val ∧ i≠j ∧ g sample i.val=d.val ∧ g sample j.val=d.val) := by
  unfold Admissible
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem small_and_prime_repeat {s:ℕ→ℕ} (hs:IsA257218 s) :
    ∀ n, 1 ≤ n → (g s n ≤ 10 ∨ (g s n).Prime) →
      ∃ m, 1 ≤ m ∧ m ≠ n ∧ g s m = g s n := by
  let prefixList : List ℕ := [0, 1, 2, 3, 6, 4, 8, 10, 5, 15, 9, 18, 12, 16, 24, 30, 20, 40, 32, 48, 36, 27, 54, 72, 60, 45, 75, 25, 50, 70, 7, 14, 28, 42, 21, 63, 126, 84, 56, 112, 64, 96, 120, 80, 100, 150, 90, 108, 81, 162, 216]
  let sample (n:ℕ) : ℕ := prefixList[n]?.getD 0
  have hcert :
      (∀ n:Fin 51, 2 ≤ n.val → Admissible sample n.val (sample n.val) ∧
        (∀ y:Fin (sample n.val), ¬ Admissible sample n.val y.val)) ∧
      (∀ d:Fin 11, 1 ≤ d.val →
        ∃ i j:Fin 50, 1 ≤ i.val ∧ 1 ≤ j.val ∧ i≠j ∧ g sample i.val=d.val ∧ g sample j.val=d.val) := prefix_certificate
  have prefix_cert := hcert.1
  have prefix_twice := hcert.2
  have prefix_eq {s:ℕ→ℕ} (hs:IsA257218 s) : ∀ n:ℕ,1 ≤ n → n ≤ 50 → s n=sample n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hn50
      by_cases h:n=1
      · subst n; rw [hs.1];rfl
      have h2:2 ≤ n := by omega
      have hE:=admissible_congr (s:=s) (a:=sample) h2 (fun i hi hin=>ih i hin hi (by omega))
      have hc:=prefix_cert ⟨n,by omega⟩ h2
      have hle:s n ≤ sample n := (hs.2 n h2).2 ((hE _).mpr hc.1)
      by_contra! hne
      have hlt:s n < sample n := lt_of_le_of_ne hle hne
      exact hc.2 ⟨s n,hlt⟩ ((hE _).mp (hs.2 n h2).1)

  have g_eq_prefix {s:ℕ→ℕ} (hs:IsA257218 s) {n:ℕ} (hn:1 ≤ n) (hn':n < 50) :
      g s n=g sample n := by unfold g;rw [prefix_eq hs n hn (by omega),prefix_eq hs (n+1) (by omega) (by omega)]


  have repeat_small {s:ℕ→ℕ} (hs:IsA257218 s) {n:ℕ} (hn:1 ≤ n) (hsmall:g s n ≤ 10) :
      ∃ m,1 ≤ m ∧ m ≠ n ∧ g s m=g s n := by
    obtain ⟨i,j,hi,hj,hne,h1,h2⟩:=prefix_twice ⟨g s n,by omega⟩ (g_pos hs hn)
    have hi' := g_eq_prefix hs hi i.isLt
    have hj' := g_eq_prefix hs hj j.isLt
    by_cases h:i.val=n
    · refine ⟨j.val,hj,?_,hj'.trans h2⟩
      intro he
      exact hne (Fin.ext (by omega))
    · exact ⟨i.val,hi,h,hi'.trans h1⟩

  have one_exhausted {s:ℕ→ℕ} (hs:IsA257218 s) {n:ℕ} (hn:3 ≤ n) : g s n ≠ 1 := by
    intro h
    have h1:g s 1=1 := (g_eq_prefix hs (by decide) (by decide)).trans (by decide)
    have h2:g s 2=1 := (g_eq_prefix hs (by decide) (by decide)).trans (by decide)
    have hle:gcdCount s (n+1) 1 < 2 := h ▸ g_admissible (n:=n) hs (by omega)
    unfold gcdCount at hle
    have hsub : ({2,3}:Finset ℕ) ⊆ (Icc 2 (n+1-1)).filter (fun i=>Nat.gcd (s (i-1)) (s i)=1) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,h1⟩
      · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,h2⟩
    have hcard:=card_le_card hsub
    have hc:({2,3}:Finset ℕ).card=2 := by decide
    omega

  have repeat_prime {s:ℕ→ℕ} (hs:IsA257218 s) {n:ℕ} (hn:1 ≤ n) (hp:(g s n).Prime) :
      ∃ m,1 ≤ m ∧ m ≠ n ∧ g s m=g s n := by
    by_cases hsmall:g s n ≤ 10
    · exact repeat_small hs hn hsmall
    obtain ⟨j,hj,hval⟩:=color_visited hs hn (rfl:g s n=g s n)
    have hj1:1 ≤ j := (mem_Icc.mp hj).1
    have hj4:4 ≤ j := by
      by_contra! hh
      have he:=prefix_eq hs j hj1 (by omega)
      have hB:s j ≤ 3 := by rw [he];interval_cases j <;> decide
      omega
    have hleft:g s (j-1) ∣ g s n := by
      rw [←hval]
      unfold g
      rw [show j-1+1=j by omega]
      exact Nat.gcd_dvd_right _ _
    have hright:g s j ∣ g s n := by
      rw [←hval]
      exact Nat.gcd_dvd_left _ _
    have h1 : g s (j-1)=g s n :=
      (hp.eq_one_or_self_of_dvd _ hleft).resolve_left (one_exhausted hs (by omega))
    have h2 : g s j=g s n :=
      (hp.eq_one_or_self_of_dvd _ hright).resolve_left (one_exhausted hs (by omega))
    by_cases he:j=n
    · exact ⟨j-1,by omega,by omega,h1⟩
    · exact ⟨j,hj1,he,h2⟩

  intro n hn h
  rcases h with h|h
  · exact repeat_small hs hn h
  · exact repeat_prime hs hn h


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256918.main := by
  intro h1 h2 s hs n hn
  by_cases h : g s n ≤ 10 ∨ (g s n).Prime
  · exact small_and_prime_repeat hs n hn h
  push_neg at h
  obtain ⟨C,B,hC,hB⟩ := h2 s hs (g s n) h.1 h.2 ⟨n,hn,rfl⟩
  obtain ⟨N,p,hNB,hp,hbig,hnew⟩ := h1 s hs (C*g s n) B
  have hb := hB N hNB
  have hc : C*(p*g s n) < C*((Finset.Icc 1 N).filter (fun i => g s n ∣ s i)).card := calc
    _ = (C*g s n)*p := by ring
    _ < N := hbig
    _ ≤ _ := hb
  exact overload_repeats hs hn hp hnew (Nat.lt_of_mul_lt_mul_left hc)

end OMA.R_oeis_a256918_R1
