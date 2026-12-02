import OMAReductions.R_oeis_a005528_R1
import Mathlib

/-!
Exact prime-root decomposition for Størmer's counting density. Each
positive index has at most one prime divisor p>=2*k, and each prime
has at most one root with 0<2*k<=p (using the difference of squares).
Thus primes at most 2*N contribute o(N), by Mathlib's Chebyshev bound,
without any conjectural hypothesis. For larger primes the inequality
2*k<=p is automatic. The only odd prime moduli that contribute have
p=1 mod4, by the quadratic character of -1. The expected count at
each such modulus is 2*N/p. Separate its harmonic prime main term
(Mertens in the progression 1 mod4) from the signed root discrepancies
in the two ranges p²<=N³ and N³<p². No assumption on the individual
prime modulus error is made. The distinct-root argument is in the same
spirit as the argument for distinct primes in @hafidh561's parent and
the sibling LCM reduction, but here it gives an exact counting identity.
-/
namespace OMA.R_oeis_a005528_R1_H1_R1
open OMA.S_oeis_a005528 Filter Finset
open scoped Topology Classical BigOperators

lemma unique_large {k p q : ℕ} (hk : 0<k) (hp : p.Prime) (hq : q.Prime)
    (hpdiv : p∣k^2+1) (hqdiv : q∣k^2+1) (hkp : 2*k≤p) (hkq : 2*k≤q) : p=q := by
  by_contra hne
  have hco := (Nat.coprime_primes hp hq).mpr hne
  have hd := hco.mul_dvd_of_dvd_of_dvd hpdiv hqdiv
  have hle := Nat.le_of_dvd (by positivity : 0<k^2+1) hd
  have hm := Nat.mul_le_mul hkp hkq
  nlinarith

lemma unique_root {p i j : ℕ} (hp : p.Prime) (hi : 0 < i) (hj : 0 < j)
    (hip : 2*i≤p) (hjp : 2*j≤p) (hdi : p∣i^2+1) (hdj : p∣j^2+1) : i=j := by
  have hlt {a b : ℕ} (hab : a < b) (ha : 0 < a) (hbp : 2*b≤p)
      (hda : p∣a^2+1) (hdb : p∣b^2+1) : False := by
    have hid : b^2+1 = (a^2+1)+(b-a)*(b+a) := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab.le
      rw [Nat.add_sub_cancel_left]
      ring
    have hmul := (Nat.dvd_add_right hda).mp (hid ▸ hdb)
    rcases hp.dvd_mul.mp hmul with h|h
    · have := Nat.le_of_dvd (by omega : 0<b-a) h
      omega
    · have := Nat.le_of_dvd (by omega : 0<b+a) h
      omega
  rcases lt_trichotomy i j with h|h|h
  · exact (hlt h hi hjp hdi hdj).elim
  · exact h
  · exact (hlt h hj hip hdj hdi).elim

lemma root_mod4 {p k : ℕ} (hp : p.Prime) (h2 : 2<p) (hd : p∣k^2+1) : p%4=1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hzero : ((k^2+1:ℕ):ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hzero
  have hs : IsSquare (-1:ZMod p) := ⟨(k:ZMod p),by linear_combination -hzero⟩
  have hn := ZMod.exists_sq_eq_neg_one_iff.mp hs
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  omega

lemma count_pairs (N : ℕ) :
    Nat.count IsTerm N =
      ∑ p∈Nat.primesLE (N^2+1), ((range N).filter fun k =>
        0<k ∧ p∣k^2+1 ∧ 2*k≤p).card := by
  classical
  let P := Nat.primesLE (N^2+1)
  let A := (range N).filter IsTerm
  let E := (P ×ˢ range N).filter fun w => 0<w.2 ∧ w.1∣w.2^2+1 ∧ 2*w.2≤w.1
  have hproj : E.image Prod.snd = A := by
    ext k
    constructor
    · intro hk
      obtain ⟨⟨p,j⟩,he,hj⟩ := mem_image.mp hk
      change j=k at hj
      subst j
      obtain ⟨hm,hk0,hd,hkp⟩ := mem_filter.mp he
      obtain ⟨hp,hkN⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨hkN,hk0,p,(Nat.mem_primesLE.mp hp).2,hd,hkp⟩
    · intro hk
      obtain ⟨hkN,hk0,p,hp,hd,hkp⟩ := mem_filter.mp hk
      have hpN : p≤N^2+1 := (Nat.le_of_dvd (by positivity) hd).trans
        (by nlinarith [Nat.pow_le_pow_left (mem_range.mp hkN).le 2])
      exact mem_image.mpr ⟨(p,k),mem_filter.mpr
        ⟨mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hpN,hp⟩,hkN⟩,hk0,hd,hkp⟩,rfl⟩
  have hinj : (E : Set (ℕ×ℕ)).InjOn Prod.snd := by
    rintro ⟨p,k⟩ he ⟨q,j⟩ hf hj
    change k=j at hj
    subst j
    obtain ⟨hmp,hk,hdp,hkp⟩ := mem_filter.mp he
    obtain ⟨hmq,_,hdq,hkq⟩ := mem_filter.mp hf
    have hp := (Nat.mem_primesLE.mp (mem_product.mp hmp).1).2
    have hq := (Nat.mem_primesLE.mp (mem_product.mp hmq).1).2
    have h := unique_large hk hp hq hdp hdq hkp hkq
    change p=q at h
    subst q
    rfl
  rw [Nat.count_eq_card_filter_range,←show A=(range N).filter IsTerm by rfl,←hproj,
      card_image_of_injOn hinj]
  change E.card=_
  dsimp only [E]
  rw [card_filter,sum_product]
  apply sum_congr rfl
  intro p _
  rw [card_filter]

lemma small_bound (N : ℕ) :
    (∑ p∈(Nat.primesLE (N^2+1)).filter (fun p=>p≤2*N),
      ((range N).filter fun k=>0<k ∧ p∣k^2+1 ∧ 2*k≤p).card) ≤ Nat.primeCounting (2*N) := by
  classical
  let Q := (Nat.primesLE (N^2+1)).filter (fun p=>p≤2*N)
  have hbound (p : ℕ) (hp : p∈Q) :
      ((range N).filter fun k=>0<k ∧ p∣k^2+1 ∧ 2*k≤p).card≤1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨_,hi0,hdi,hip⟩ := mem_filter.mp hi
    obtain ⟨_,hj0,hdj,hjp⟩ := mem_filter.mp hj
    exact unique_root (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2 hi0 hj0 hip hjp hdi hdj
  calc
    _ ≤ ∑ p∈Q,1 := sum_le_sum hbound
    _ = Q.card := by simp
    _ ≤ (Nat.primesLE (2*N)).card := by
      apply card_le_card
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩
    _ = _ := Nat.primesLE_card_eq_primeCounting _

lemma prime_density2 :
    Tendsto (fun N : ℕ => (Nat.primeCounting (2*N):ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  have hx : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hx
  have hlim : Tendsto (fun N : ℕ => (2*(Real.log 4+1))/Real.log (2*(N:ℝ))) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply,Pi.inv_apply] using
      (tendsto_const_nhds (x:=2*(Real.log 4+1))).mul hlog.inv_tendsto_atTop
  apply squeeze_zero' (Filter.Eventually.of_forall fun N=>by positivity) _ hlim
  have h := hx.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with N hN hpos
  have hfloor : ⌊2*(N:ℝ)⌋₊=2*N := by rw [←Nat.cast_ofNat,←Nat.cast_mul,Nat.floor_natCast]
  rw [hfloor] at hN
  have hNR : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  apply (div_le_iff₀ hNR).mpr
  refine hN.trans_eq ?_
  ring

lemma count_decomp (N : ℕ) (hN : 0 < N) :
    (Nat.count IsTerm N:ℝ) =
      (∑ p∈(Nat.primesLE (N^2+1)).filter (fun p=>p≤2*N),
        (((range N).filter fun k=>0<k ∧ p∣k^2+1 ∧ 2*k≤p).card:ℝ)) +
      ∑ p∈(Nat.primesLE (N^2+1)).filter (fun p=>2*N<p ∧ p%4=1),
        (((range N).filter fun k=>0<k ∧ p∣k^2+1).card:ℝ) := by
  classical
  let P := Nat.primesLE (N^2+1)
  let L := P.filter (fun p=>2*N<p)
  let g (p : ℕ) : ℝ := (((range N).filter fun k=>0<k ∧ p∣k^2+1 ∧ 2*k≤p).card:ℝ)
  let c (p : ℕ) : ℝ := (((range N).filter fun k=>0<k ∧ p∣k^2+1).card:ℝ)
  have hsum : (Nat.count IsTerm N:ℝ)=∑ p∈P,g p := by rw [count_pairs,Nat.cast_sum]
  have hsplit := sum_filter_add_sum_filter_not P (fun p=>p≤2*N) g
  simp only [not_le] at hsplit
  have hlg : ∑ p∈L,g p = ∑ p∈L,c p := by
    apply sum_congr rfl
    intro p hp
    have hp2 := (mem_filter.mp hp).2
    dsimp [g,c]
    refine congrArg (fun F : Finset ℕ => (F.card:ℝ)) ?_
    apply filter_congr
    intro k hk
    have hlt := mem_range.mp hk
    constructor
    · exact fun h=>⟨h.1,h.2.1⟩
    · exact fun h=>⟨h.1,h.2,by omega⟩
  have hL : L.filter (fun p=>p%4=1) = P.filter (fun p=>2*N<p ∧ p%4=1) := by
    simp only [L,filter_filter]
  have hrem : ∑ p∈L,c p=∑ p∈L.filter (fun p=>p%4=1),c p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hmiss
    have hprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have hp2 : 2<p := by have := (mem_filter.mp hp).2; omega
    have hn : p%4≠1 := fun h => hmiss (mem_filter.mpr ⟨hp,h⟩)
    have he : (range N).filter (fun k=>0<k ∧ p∣k^2+1)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      exact hn (root_mod4 hprime hp2 (mem_filter.mp hk).2.2)
    simp [c,he]
  rw [hsum,←hsplit,hlg,hrem,hL]

/-- Mertens main term over the prime moduli where -1 is a square. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ => ∑ p∈(Nat.primesLE (N^2+1)).filter (fun p=>2*N<p ∧ p%4=1), (2:ℝ)/p)
    atTop (𝓝 (Real.log 2))

/-- Total signed root-count discrepancy in the medium-prime range. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
    let L := (Nat.primesLE (N^2+1)).filter (fun p=>2*N<p ∧ p%4=1)
    ∑ p∈L.filter (fun p=>p^2≤N^3),
      ((((range N).filter fun k=>0<k ∧ p∣k^2+1).card:ℝ)/(N:ℝ)-(2:ℝ)/p))
    atTop (𝓝 0)

/-- Total signed root-count discrepancy at the large prime moduli. -/
def H3 : Prop :=
  Tendsto (fun N : ℕ =>
    let L := (Nat.primesLE (N^2+1)).filter (fun p=>2*N<p ∧ p%4=1)
    ∑ p∈L.filter (fun p=>N^3<p^2),
      ((((range N).filter fun k=>0<k ∧ p∣k^2+1).card:ℝ)/(N:ℝ)-(2:ℝ)/p))
    atTop (𝓝 0)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a005528_R1.H1 := by
  intro h1 h2 h3
  classical
  let L (N : ℕ) := (Nat.primesLE (N^2+1)).filter (fun p=>2*N<p ∧ p%4=1)
  let C (N p : ℕ) : ℝ := (((range N).filter fun k=>0<k ∧ p∣k^2+1).card:ℝ)
  let S (N : ℕ) : ℝ := ∑ p∈(Nat.primesLE (N^2+1)).filter (fun p=>p≤2*N),
    (((range N).filter fun k=>0<k ∧ p∣k^2+1 ∧ 2*k≤p).card:ℝ)
  let M (N : ℕ) : ℝ := ∑ p∈L N,(2:ℝ)/p
  let E1 (N : ℕ) : ℝ := ∑ p∈(L N).filter (fun p=>p^2≤N^3),(C N p/(N:ℝ)-(2:ℝ)/p)
  let E2 (N : ℕ) : ℝ := ∑ p∈(L N).filter (fun p=>N^3<p^2),(C N p/(N:ℝ)-(2:ℝ)/p)
  have hs : Tendsto (fun N : ℕ => S N/(N:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun N=>by dsimp [S]; positivity) _ prime_density2
    intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [S]
    rw [←Nat.cast_sum]
    exact_mod_cast small_bound N
  have hm : Tendsto M atTop (𝓝 (Real.log 2)) := h1
  have he1 : Tendsto E1 atTop (𝓝 0) := h2
  have he2 : Tendsto E2 atTop (𝓝 0) := h3
  have hlim : Tendsto (fun N : ℕ => S N/(N:ℝ)+M N+E1 N+E2 N)
      atTop (𝓝 (Real.log 2)) := by
    simpa only [zero_add,add_zero] using ((hs.add hm).add he1).add he2
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hsplit : E1 N+E2 N = ∑ p∈L N,(C N p/(N:ℝ)-(2:ℝ)/p) := by
    have hf : (L N).filter (fun p=>¬p^2≤N^3) = (L N).filter (fun p=>N^3<p^2) :=
      filter_congr fun p _ => not_le
    have h := sum_filter_add_sum_filter_not (L N)
      (fun p=>p^2≤N^3) (fun p=>C N p/(N:ℝ)-(2:ℝ)/p)
    rw [hf] at h
    exact h
  have hcount : (Nat.count IsTerm N:ℝ)=S N+∑ p∈L N,C N p := count_decomp N hN
  change S N/(N:ℝ)+M N+E1 N+E2 N=(Nat.count IsTerm N:ℝ)/(N:ℝ)
  calc
    _ = S N/(N:ℝ)+(M N+(E1 N+E2 N)) := by ring
    _ = S N/(N:ℝ)+∑ p∈L N,C N p/(N:ℝ) := by
      rw [hsplit]
      congr 1
      dsimp only [M]
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro p _
      ring
    _ = _ := by rw [←sum_div,←add_div,←hcount]

end OMA.R_oeis_a005528_R1_H1_R1
