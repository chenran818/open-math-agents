import OMAReductions.R_oeis_a161942_R1
import Mathlib

/-!
Start by excluding a fixed point. For strict growth, the nonsquare and odd
conditions ensure positive 2-adic valuation in sigma. At valuation exactly
one, the factorization must have precisely one odd exponent, with both
that prime and that exponent congruent to one modulo four. At higher
valuation, at least 21 distinct primes are needed: even the ratios from the
smallest twenty odd primes have product strictly less than four. The
geometric-sum estimate and pairing proof adapt @kjeisy's desk note #764720.
The cutoff is certified by exact rational arithmetic, not floating point.
-/

namespace OMA.R_oeis_a161942_R1_H1_R1
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma
open OMA.S_oeis_a161942 (a)

lemma primeProduct20 (S : Finset ℕ) (hpc : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p)
    (hc : S.card ≤ 20) : ∏ p ∈ S, p < 4 * ∏ p ∈ S, (p-1) := by
  let P : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73}
  let r (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  let c : ℚ := 79/78
  let w (p : ℕ) : ℚ := if p∈P then r p/c else 1
  have hc1 : 1 ≤ c := by norm_num [c]
  have hc0 : 0 < c := by positivity
  have hn : P.card = 20 := by decide +kernel
  have hfinite : ∀ p : Fin 79, p.val.Prime → 3 ≤ p.val → p.val∈P := by decide +kernel
  have hrange (p : ℕ) (hp : p∈P) : 3≤p ∧ p≤73 := by
    simp [P] at hp
    omega
  have hrpos (p : ℕ) (hp : 3≤p) : 0 < r p := by
    unfold r
    have hp' : (3:ℚ) ≤ p := by exact_mod_cast hp
    exact div_pos (by linarith) (by linarith)
  have hw1 (p : ℕ) (hp : p∈P) : 1≤w p := by
    simp only [w, if_pos hp]
    apply (le_div_iff₀ hc0).mpr
    have hp' := hrange p hp
    have hlo : (3:ℚ) ≤ p := by exact_mod_cast hp'.1
    have hhi : (p:ℚ) ≤ 73 := by exact_mod_cast hp'.2
    unfold r c
    rw [one_mul]
    apply (le_div_iff₀ (by linarith : 0<(p:ℚ)-1)).mpr
    linarith
  have hw0 (p : ℕ) : 0≤w p := by
    by_cases hp : p∈P
    · exact le_trans (by norm_num) (hw1 p hp)
    · simp [w,hp]
  have hrw (p : ℕ) (hp : p∈P) : r p = c*w p := by
    simp only [w,if_pos hp]
    field_simp
  have hle (p : ℕ) (hp : p∈S) : r p≤c*w p := by
    by_cases hp' : p∈P
    · exact (hrw p hp').le
    · have hlarge : 79≤p := by
        by_contra! hs
        exact hp' (hfinite ⟨p,hs⟩ (hpc p hp).1 (hpc p hp).2)
      have hbig : (79:ℚ)≤p := by exact_mod_cast hlarge
      unfold r
      simp only [w, if_neg hp', mul_one]
      unfold c
      apply (div_le_iff₀ (by linarith : 0 < (p:ℚ)-1)).mpr
      linarith
  have hwle : (∏ p∈S,w p) ≤ ∏ p∈P,w p := by
    rw [← prod_subset (inter_subset_left : S∩P⊆S) (f:=w) (fun p hp hn => by
      have hnp : p∉P := fun h => hn (mem_inter.mpr ⟨hp,h⟩)
      simp [w,hnp])]
    exact prod_le_prod_of_subset_of_one_le inter_subset_right (fun p _ => hw0 p)
      (fun p hp _ => hw1 p hp)
  have hprod : (∏ p∈S,r p) < 4 := calc
    _ ≤ ∏ p∈S,c*w p := prod_le_prod (fun p hp => (hrpos p (hpc p hp).2).le) hle
    _ = c^S.card * ∏ p∈S,w p := by rw [prod_mul_distrib,prod_const]
    _ ≤ c^20 * ∏ p∈P,w p := mul_le_mul (pow_le_pow_right₀ hc1 hc) hwle
      (prod_nonneg fun p _ => hw0 p) (by positivity)
    _ = ∏ p∈P,r p := by
      rw [← hn, ← prod_const, ← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      exact (hrw p hp).symm
    _ < 4 := by dsimp [P,r]; decide +kernel
  have hEq (p : ℕ) (hp : p∈S) : r p = (p:ℚ)/((p-1:ℕ):ℚ) := by
    unfold r
    rw [Nat.cast_sub (by have := (hpc p hp).2; omega)]
    norm_num
  have hden : 0 < (∏ p∈S,(p-1:ℕ) : ℚ) := by
    exact prod_pos fun p hp => by
      have h : 0<p-1 := by have := (hpc p hp).2; omega
      exact_mod_cast h
  have hR : (∏ p∈S,r p) = (∏ p∈S,(p:ℚ))/(∏ p∈S,((p-1:ℕ):ℚ)) := by
    rw [← prod_div_distrib]
    exact prod_congr rfl hEq
  rw [hR] at hprod
  have h := (div_lt_iff₀ hden).mp hprod
  rw [← Nat.cast_prod, ← Nat.cast_prod] at h
  exact_mod_cast h

lemma pair_dvd (p j : ℕ) : p+1 ∣ ∑ i ∈ range (2*j+2), p^i := by
  induction j with
  | zero => simp [Finset.sum_range_succ, add_comm]
  | succ j ih =>
    rw [show 2*(j+1)+2 = (2*j+2)+1+1 by omega, sum_range_succ, sum_range_succ]
    rw [add_assoc, pow_succ p (2*j+2)]
    apply dvd_add ih
    exact ⟨p^(2*j+2), by ring⟩

lemma oddFactor {m p : ℕ} (hm : Odd m) (hp : p∈m.primeFactors) : 3 ≤ p ∧ Odd p := by
  have h := Nat.mem_primeFactors.mp hp
  have hpodd : Odd p := by
    obtain ⟨b,hb⟩ := h.2.1
    exact (Nat.odd_mul.mp (hb ▸ hm)).1
  have hp2 := h.1.two_le
  exact ⟨by rw [Nat.odd_iff] at hpodd; omega,hpodd⟩

lemma descent20 {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hc : m.primeFactors.card≤20) (hv : 2≤(σ 1 m).factorization 2) : a m < m := by
  let S := m.primeFactors
  let geom (p : ℕ) := ∑ i ∈ range (m.factorization p+1), p^i
  have hs : σ 1 m = ∏ p ∈ S, geom p := by
    simpa [S,geom] using sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1)
      (by omega : m ≠ 0)
  have hp (p : ℕ) (hp : p∈S) : 1<p := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hgeom (p : ℕ) (hp' : p∈S) : geom p*(p-1) < p^(m.factorization p)*p := by
    have he := geom_sum_mul_add (p-1) (m.factorization p+1)
    rw [Nat.sub_add_cancel (hp p hp').le,pow_succ] at he
    dsimp [geom]
    omega
  have hmul := Finset.prod_lt_prod_of_nonempty (f := fun p => geom p*(p-1))
    (fun p hp' => by
      have hg : 0 < geom p := Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨0,by simp,by simp⟩
      exact Nat.mul_pos hg (by have := hp p hp'; omega))
    hgeom (show S.Nonempty from ⟨m.minFac,Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩⟩)
  rw [prod_mul_distrib,prod_mul_distrib,← hs,← Nat.prod_primeFactors_pow_factorization (by omega : m≠0)] at hmul
  have hbudget := primeProduct20 S (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,(oddFactor ho hp).1⟩) hc
  have hsig : σ 1 m < m*4 := by
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ p∈S,(p-1))
    exact hmul.trans (by calc
      m*(∏ p∈S,p) < m*(4*∏ p∈S,(p-1)) := Nat.mul_lt_mul_of_pos_left hbudget (by omega)
      _ = (m*4)*∏ p∈S,(p-1) := by ring)
  change σ 1 m / 2^(σ 1 m).factorization 2 < m
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  exact hsig.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) hv))

lemma valuation_one_shape {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hv : (σ 1 m).factorization 2 = 1) :
    ∃ p ∈ m.primeFactors, p%4=1 ∧ m.factorization p%4=1 ∧
      ∀ q ∈ m.primeFactors, q≠p → Even (m.factorization q) := by
  let S := m.primeFactors
  let geom (p : ℕ) := ∑ i ∈ range (m.factorization p+1), p^i
  let v (p : ℕ) := (geom p).factorization 2
  have hs : σ 1 m = ∏ p∈S, geom p := by
    simpa [S,geom] using sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1)
      (by omega : m≠0)
  have hg0 (p : ℕ) : geom p ≠ 0 := by
    exact (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,by simp,by simp⟩).ne'
  have hsum : ∑ p∈S,v p = 1 := by
    rw [hs,Nat.factorization_prod_apply (fun p _ => hg0 p)] at hv
    exact hv
  obtain ⟨p,hp,hvp⟩ := Finset.sum_pos_iff.mp (show 0 < ∑ p∈S,v p by omega)
  have hvp1 : v p=1 := by
    have h := Finset.single_le_sum (f:=v) (fun x _ => Nat.zero_le _) hp
    omega
  have hvq0 (q : ℕ) (hq : q∈S) (hne : q≠p) : v q=0 := by
    have htotal := Finset.sum_erase_add S v hp
    have hq' := Finset.mem_erase.mpr ⟨hne,hq⟩
    have h := Finset.single_le_sum (f:=v) (fun x _ => Nat.zero_le _) hq'
    omega
  have geomOdd (q : ℕ) (hq : q∈S) : Odd (geom q) ↔ Even (m.factorization q) := by
    dsimp [geom]
    rw [Finset.odd_sum_iff_odd_card_odd]
    have hf : (range (m.factorization q+1)).filter (fun i => Odd (q^i)) =
        range (m.factorization q+1) :=
      filter_true_of_mem (fun i _ => (oddFactor ho hq).2.pow)
    rw [hf,card_range,Nat.odd_iff,Nat.even_iff]
    omega
  have h2 : 2∣geom p := by
    have h := (Nat.prime_two.pow_dvd_iff_le_factorization (hg0 p) (k:=1)).mpr
      (show 1 ≤ (geom p).factorization 2 by change 1≤v p; omega)
    simpa using h
  have hoddexp : Odd (m.factorization p) := by
    rw [← Nat.not_even_iff_odd]
    intro he
    exact (Nat.not_even_iff_odd.mpr ((geomOdd p hp).mpr he)) (even_iff_two_dvd.mpr h2)
  have hn4 : ¬4∣geom p := by
    intro h
    have hge := (Nat.prime_two.pow_dvd_iff_le_factorization (hg0 p) (k:=2)).mp h
    change 2≤v p at hge
    omega
  have hp4 : p%4=1 := by
    have hpo := Nat.odd_iff.mp (oddFactor ho hp).2
    by_contra! h
    have hpm : p%4=3 := by omega
    have hdiv : 4∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨j,hj⟩ := hoddexp
    apply hn4
    apply hdiv.trans
    dsimp [geom]
    rw [hj,show 2*j+1+1=2*j+2 by omega]
    exact pair_dvd p j
  have he4 : m.factorization p%4=1 := by
    have heo := Nat.odd_iff.mp hoddexp
    by_contra! h
    have hem : (m.factorization p+1)%4=0 := by omega
    have hpMod : p ≡ 1 [MOD 4] := hp4
    have hmod : geom p ≡ m.factorization p+1 [MOD 4] := by
      dsimp [geom]
      have hh := Nat.ModEq.sum (s:=range (m.factorization p+1))
        (f:=fun i => p^i) (g:=fun _ => 1) (fun i _ => by simpa using hpMod.pow i)
      simpa using hh
    apply hn4
    apply Nat.dvd_of_mod_eq_zero
    exact hmod.trans (show m.factorization p+1 ≡ 0 [MOD 4] from hem)
  refine ⟨p,hp,hp4,he4,?_⟩
  intro q hq hne
  apply (geomOdd q hq).mp
  apply Nat.not_even_iff_odd.mp
  intro he
  have hd := even_iff_two_dvd.mp he
  have hpos := Nat.prime_two.factorization_pos_of_dvd (hg0 q) hd
  change 0<v q at hpos
  have hz := hvq0 q hq hne
  omega

/-- No nonsquare odd fixed point: includes the odd-perfect-number obstruction. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ¬IsSquare m → a m ≠ m

/-- Strict growth at 2-adic valuation one has Euler's special-prime shape. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → m < a m →
    (σ 1 m).factorization 2 = 1 →
    (∃ p ∈ m.primeFactors, p%4=1 ∧ m.factorization p%4=1 ∧
      ∀ q ∈ m.primeFactors, q≠p → Even (m.factorization q)) →
    ∃ k, a^[k] m < m

/-- Higher 2-adic valuation cannot grow with fewer than 21 distinct primes. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ¬IsSquare m → m < a m →
    2 ≤ (σ 1 m).factorization 2 → 21 ≤ m.primeFactors.card →
    ∃ k, a^[k] m < m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a161942_R1.H1 := by
  intro hfixed hEuler hlarge m hm ho hns hab
  by_cases hd : a m < m
  · exact ⟨1, by simpa using hd⟩
  have hgt : m < a m := lt_of_le_of_ne (by omega) (Ne.symm (hfixed m hm ho hns))
  have hev : Even (σ 1 m) := by
    rw [← Nat.not_odd_iff_even]
    exact fun h => hns (OMA.R_oeis_a161942_R1.square_of_sigma_odd m ho h)
  have hpos : 0 < (σ 1 m).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (sigma_pos 1 m (by omega)).ne'
      (even_iff_two_dvd.mp hev)
  by_cases h1 : (σ 1 m).factorization 2 = 1
  · exact hEuler m hm ho hgt h1 (valuation_one_shape hm ho h1)
  · have hv : 2 ≤ (σ 1 m).factorization 2 := by omega
    have hcard : 21 ≤ m.primeFactors.card := by
      by_contra! hc
      exact hd (descent20 hm ho (by omega) hv)
    exact hlarge m hm ho hns hgt hv hcard

end OMA.R_oeis_a161942_R1_H1_R1
