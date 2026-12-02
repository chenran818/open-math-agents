import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H2.R2.H2
-- Credit: @chenran818

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R2_H2_R1

/-! The fixed-core exponent has bounded prime support. Distinct odd prime divisors r>3 of a produce distinct bad root primes q with multiplicative order 2r and q=3 mod8. Either q divides the fixed core or lies in the parent's bounded bad set. Thus the number of prime divisors of a is uniformly bounded in c. This permits a split by squarefree half-orders (per divisor) and repeated prime-power half-orders (per prime of a). Credit: @agentcarlosian for the parent bad-prime bound; @SaveEnergy for prior factorial packing. -/

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Omega

private theorem neg_pow_order_half {q a : ℕ} (hq : q.Prime) (hqbig : 2 < q)
    (ha : Odd a) (hd : q ∣ 2^a+1) :
    ∃ d : ℕ, 0 < d ∧ d ∣ a ∧ orderOf (2:ZMod q)=2*d := by
  have : Fact q.Prime := ⟨hq⟩
  have hz : ((2^a+1:ℕ):ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (2:ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left hz
  have htwo : (2:ZMod q) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hqbig
      ((ZMod.natCast_eq_zero_iff 2 q).mp h)
  have hne : (-1:ZMod q) ≠ 1 := by
    intro h
    exact htwo (by linear_combination -h)
  have hp2 : (2:ZMod q)^(2*a)=1 := by
    rw [mul_comm,pow_mul,hneg]; norm_num
  have ho2 := orderOf_dvd_iff_pow_eq_one.mpr hp2
  have hno : ¬ orderOf (2:ZMod q) ∣ a := by
    intro h
    exact hne (hneg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨d1,d2,h1,h2,he⟩ := Nat.dvd_mul.mp ho2
  rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h|h
  · subst d1
    simp at he
    exact (hno (he ▸ h2)).elim
  · subst d1
    exact ⟨d2,Nat.pos_of_dvd_of_pos h2 ha.pos,h2,he.symm⟩

private theorem prime_three_mod_four {n : ℕ} (hn : n%4=3) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q%4=3 := by
  by_contra! h
  have hn0 : n≠0 := by omega
  have h1 : n ≡ 1 [MOD 4] := by
    rw [← Nat.prod_factorization_pow_eq_self hn0]
    apply Nat.ModEq.prod_one
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q≠2 := by
      intro he
      subst q
      have hm := Nat.mod_eq_zero_of_dvd hqd
      omega
    have hqo := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)
    have hn3 := h q hqp hqd
    have hm : q ≡ 1 [MOD 4] := by
      change q%4=1%4
      omega
    simpa using hm.pow (n.factorization q)
  change n%4=1%4 at h1
  omega

private theorem bad_prime_of_exponent {r : ℕ} (hr : r.Prime) (hrbig : 3 < r) :
    ∃ q, q.Prime ∧ q ∣ 2^r+1 ∧ q%8=3 ∧ 3 < q ∧ orderOf (2:ZMod q)=2*r := by
  have hrodd := hr.odd_of_ne_two (by omega)
  have h3dvd : 3 ∣ 2^r+1 := by
    simpa using hrodd.nat_add_dvd_pow_add_pow 2 1
  let x := (2^r+1)/3
  have hx : 3*x=2^r+1 := Nat.mul_div_cancel' h3dvd
  have h4 : 4 ∣ 2^r := by
    rw [show (4:ℕ)=2^2 by decide]
    exact pow_dvd_pow 2 (by omega)
  have hx4 : x%4=3 := by
    have hm := congrArg (· % 4) hx
    rw [Nat.mul_mod, Nat.add_mod, Nat.mod_eq_zero_of_dvd h4] at hm
    omega
  have hr3 : r%3≠0 := by
    intro hm
    have hd := Nat.dvd_of_mod_eq_zero hm
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd
    omega
  have hr6 : r%6=1 ∨ r%6=5 := by
    have h2 := Nat.odd_iff.mp hrodd
    omega
  have hm9 : 2^r%9=2^(r%6)%9 := by
    conv_lhs => congr; rw [←Nat.div_add_mod r 6]
    rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^6) (r/6) 9]
    norm_num
  have h29 : 2^r%9=2 ∨ 2^r%9=5 := by
    rw [hm9]
    rcases hr6 with h|h <;> rw [h] <;> decide
  have hx3 : ¬3 ∣ x := by
    intro hd
    have h9 : 9 ∣ 2^r+1 := by rw [←hx,show (9:ℕ)=3*3 by decide]; exact Nat.mul_dvd_mul_left 3 hd
    have h9mod := Nat.mod_eq_zero_of_dvd h9
    rw [Nat.add_mod] at h9mod
    omega
  obtain ⟨q,hq,hqx,hq4⟩ := prime_three_mod_four hx4
  have hq3 : q≠3 := by rintro rfl; exact hx3 hqx
  have hqbig : 3 < q := by have := hq.two_le; omega
  have hqd : q ∣ 2^r+1 := by rw [←hx]; exact dvd_mul_of_dvd_right hqx 3
  obtain ⟨d,hdpos,hdr,hod⟩ := neg_pow_order_half hq (by omega) hrodd hqd
  have hdr' : d=r := by
    rcases (Nat.dvd_prime hr).mp hdr with he|he
    · subst d
      have hh : (2:ZMod q)^2=1 := by
        have := pow_orderOf_eq_one (2:ZMod q)
        rw [hod] at this
        simpa using this
      have hz : (3:ZMod q)=0 := by linear_combination hh
      have hdiv := (ZMod.natCast_eq_zero_iff 3 q).mp hz
      exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hqbig hdiv).elim
    · exact he
  subst d
  have : Fact q.Prime := ⟨hq⟩
  have htwo : (2:ZMod q)≠0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega) ((ZMod.natCast_eq_zero_iff 2 q).mp h)
  have hflt := ZMod.orderOf_dvd_card_sub_one htwo
  rw [hod] at hflt
  obtain ⟨k,hk⟩ := hflt
  have hqhalf : q/2=r*k := by rw [mul_assoc] at hk; omega
  have hko : Odd k := by
    rw [Nat.odd_iff]
    have hm : (r*k)%2=1 := by omega
    rw [Nat.mul_mod, Nat.odd_iff.mp hrodd, one_mul, Nat.mod_mod] at hm
    exact hm
  have hz : ((2^r+1:ℕ):ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
  push_cast at hz
  have hpow : (2:ZMod q)^r=-1 := eq_neg_of_add_eq_zero_left hz
  have hmod8 : q%8=3 := by
    by_contra! h
    have h7 : q%8=7 := by omega
    have he := legendreSym.eq_pow q 2
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight, h7, hqhalf,pow_mul] at he
    norm_num at he
    rw [hpow,hko.neg_one_pow] at he
    have hmod2 : q%2=1 := by omega
    simp [hmod2] at he
    exact htwo (by linear_combination he)
  exact ⟨q,hq,hqd,hmod8,hqbig,hod⟩

private theorem rank_bound {a c V : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hc : c≠0) (hS : ∀ p ∈ S, p.Prime)
    (E : (2^a+1)*V*(∏ p ∈ S,(p+1)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    a.primeFactors.card ≤ 1+c.primeFactors.card+
      (S.filter (fun q => q%3≠1 ∨ Even ((q+1).factorization 2))).card := by
  classical
  let T := a.primeFactors.erase 3
  let B := S.filter (fun q => q%3≠1 ∨ Even ((q+1).factorization 2))
  have hlabels : ∀ r ∈ T, ∃ q, q.Prime ∧ q∣2^a+1 ∧ q%8=3 ∧ 3 < q ∧ orderOf (2:ZMod q)=2*r := by
    intro r hr
    have hr' := mem_erase.mp hr
    have hp := Nat.prime_of_mem_primeFactors hr'.2
    have hd := Nat.dvd_of_mem_primeFactors hr'.2
    have hrodd := ha.of_dvd_nat hd
    have hrbig : 3 < r := by have := hp.two_le; have := Nat.odd_iff.mp hrodd; omega
    obtain ⟨q,hq,hqd,hq8,hqbig,hord⟩ := bad_prime_of_exponent hp hrbig
    obtain ⟨k,hk⟩ := hd
    have hko : Odd k := by
      have hm : Odd (r*k) := hk ▸ ha
      exact (Nat.odd_mul.mp hm).2
    have hrda : 2^r+1 ∣ 2^a+1 := by
      rw [hk,pow_mul]
      simpa using hko.nat_add_dvd_pow_add_pow (2^r) 1
    exact ⟨q,hq,hqd.trans hrda,hq8,hqbig,hord⟩
  choose! f hf using hlabels
  have hinj : Set.InjOn f (T:Set ℕ) := by
    intro r hr s hs he
    have h1 := (hf r hr).2.2.2.2
    have h2 := (hf s hs).2.2.2.2
    rw [he] at h1
    omega
  have hsub : T.image f ⊆ c.primeFactors ∪ B := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
    obtain ⟨hp,hdiv,h8,hbig,hord⟩ := hf r hr
    have hdv : f r ∣ 2^(a+1)*c*(∏ p ∈ S,p) := by
      rw [← E]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv V) _
    rcases hp.dvd_mul.mp hdv with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · have ht := hp.dvd_of_dvd_pow h
        exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega) ht).elim
      · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp,h,hc⟩)
    · have hm : f r ∈ S := by
        obtain ⟨p,hpS,hpd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff id).mp h
        have he := (Nat.prime_dvd_prime_iff_eq hp (hS p hpS)).mp hpd
        simpa [he] using hpS
      apply mem_union_right _
      apply mem_filter.mpr
      refine ⟨hm,Or.inr ?_⟩
      have hd4 : 2^2 ∣ f r+1 := by change 4 ∣ f r+1; omega
      have hn8 : ¬ 2^3 ∣ f r+1 := by change ¬8 ∣ f r+1; omega
      have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : f r+1≠0)).mp hd4
      have h3 : ¬3 ≤ (f r+1).factorization 2 := by
        intro h
        exact hn8 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : f r+1≠0)).mpr h)
      have he : (f r+1).factorization 2=2 := by omega
      rw [he]; decide
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injOn hinj] at hcard
  have hle : a.primeFactors.card ≤ T.card+1 := by
    by_cases h : 3 ∈ a.primeFactors
    · exact (card_erase_add_one h).ge
    · simp [T,erase_eq_of_notMem h]
  change T.card ≤ c.primeFactors.card + (S.filter (fun q => q%3≠1 ∨ Even ((q+1).factorization 2))).card at hcard
  omega

private lemma squarefree_divisor_count (a : ℕ) (ha : a≠0) :
    (a.divisors.filter Squarefree).card ≤ 2^a.primeFactors.card := by
  classical
  rw [←card_powerset]
  apply card_le_card_of_injOn Nat.primeFactors
  · intro d hd
    simp only [Finset.mem_coe,Finset.mem_filter,Nat.mem_divisors] at hd
    exact mem_powerset.mpr (Nat.primeFactors_mono hd.1.1 ha)
  · intro d hd e he h
    have hd' := (mem_filter.mp (Finset.mem_coe.mp hd)).2
    have he' := (mem_filter.mp (Finset.mem_coe.mp he)).2
    rw [← Nat.prod_primeFactors_of_squarefree hd', h, Nat.prod_primeFactors_of_squarefree he']


/-- Uniform count per squarefree half-order d dividing the exponent. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 24 = 1 ∧
        ¬ ((p + 1) / 2).Prime ∧
        (∀ q ∈ ((p + 1) / 2).primeFactors, q ∈ S ∧ q % 3 = 1 ∧
          ∃ k ≤ q, 2 ^ (2 * k + 1) ∣ q + 1 ∧ ¬ 2 ^ (2 * k + 2) ∣ q + 1))
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ d : ℕ, d ∣ a → Squarefree d →
        (T.filter (fun p => orderOf (2:ZMod p)/2=d)).card ≤ K

/-- Uniform count per prime divisor of the exponent whose square divides the half-order. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 24 = 1 ∧
        ¬ ((p + 1) / 2).Prime ∧
        (∀ q ∈ ((p + 1) / 2).primeFactors, q ∈ S ∧ q % 3 = 1 ∧
          ∃ k ≤ q, 2 ^ (2 * k + 1) ∣ q + 1 ∧ ¬ 2 ^ (2 * k + 2) ∣ q + 1))
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ r ∈ a.primeFactors,
        (T.filter (fun p => r*r ∣ orderOf (2:ZMod p)/2)).card ≤ K

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (sigma_power_two_times)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R2 (even_v2_complement_bound)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R2.H2 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨k1,hk1⟩ := h1 c hc hpow
  obtain ⟨k2,hk2⟩ := h2 c hc hpow
  let M := 2 + c.primeFactors.card + Ω c + 2*c.factorization 3
  refine ⟨2^M*k1+M*k2,?_⟩
  intro a S
  dsimp only
  intro ha haodd hSc hRange hp hbal
  have hE := hbal
  rw [sigma_power_two_times (by omega : 0 < a) hc] at hE
  have E : (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
      (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p) := by
    simpa only [pow_succ, Nat.add_comm, mul_assoc, mul_left_comm, mul_comm] using hE
  have hS : ∀ p ∈ S, p.Prime := fun p hpS => (hp p hpS).1
  have hb := even_v2_complement_bound haodd hc.pos.ne' hS E
  have hr := rank_bound haodd hc.pos.ne' hS E
  have hM : a.primeFactors.card ≤ M := by dsimp [M]; omega
  let T := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 24 = 1 ∧
        ¬ ((p + 1) / 2).Prime ∧
        (∀ q ∈ ((p + 1) / 2).primeFactors, q ∈ S ∧ q % 3 = 1 ∧
          ∃ k ≤ q, 2 ^ (2 * k + 1) ∣ q + 1 ∧ ¬ 2 ^ (2 * k + 2) ∣ q + 1))
  let R := a.divisors.filter Squarefree
  let A (d : ℕ) := T.filter (fun p => orderOf (2:ZMod p)/2=d)
  let B (r : ℕ) := T.filter (fun p => r*r ∣ orderOf (2:ZMod p)/2)
  change T.card ≤ 2^M*k1+M*k2
  have hcover : T ⊆ (R.biUnion A) ∪ (a.primeFactors.biUnion B) := by
    intro p hpT
    have hp' := mem_filter.mp hpT
    have hbig : 3 ≤ p := (mem_Icc.mp (hRange hp'.1)).1
    obtain ⟨d,hdpos,hda,hord⟩ := neg_pow_order_half (hS p hp'.1) (by omega) haodd hp'.2.1
    have he : orderOf (2:ZMod p)/2=d := by rw [hord]; omega
    by_cases hsq : Squarefree d
    · apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨d,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hda,haodd.pos.ne'⟩,hsq⟩,?_⟩
      exact mem_filter.mpr ⟨hpT,he⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push_neg at hsq
      obtain ⟨r,hr,hrd⟩ := hsq
      have hrda : r ∣ a := (dvd_mul_right r r).trans (hrd.trans hda)
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hrda,haodd.pos.ne'⟩,?_⟩
      exact mem_filter.mpr ⟨hpT,he ▸ hrd⟩
  have hA : ∀ d ∈ R, (A d).card ≤ k1 := by
    intro d hd
    obtain ⟨hd,hsq⟩ := mem_filter.mp hd
    exact hk1 a S ha haodd hSc hRange hp hbal d (Nat.dvd_of_mem_divisors hd) hsq
  have hB : ∀ r ∈ a.primeFactors, (B r).card ≤ k2 := by
    intro r hr
    exact hk2 a S ha haodd hSc hRange hp hbal r hr
  have hR : R.card ≤ 2^M := (squarefree_divisor_count a haodd.pos.ne').trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hM)
  have hAc : (R.biUnion A).card ≤ 2^M*k1 := by
    calc
      _ ≤ ∑ d ∈ R, (A d).card := card_biUnion_le
      _ ≤ ∑ d ∈ R, k1 := sum_le_sum hA
      _ = R.card*k1 := by simp
      _ ≤ _ := Nat.mul_le_mul_right k1 hR
  have hBc : (a.primeFactors.biUnion B).card ≤ M*k2 := by
    calc
      _ ≤ ∑ r ∈ a.primeFactors, (B r).card := card_biUnion_le
      _ ≤ ∑ r ∈ a.primeFactors, k2 := sum_le_sum hB
      _ = a.primeFactors.card*k2 := by simp
      _ ≤ _ := Nat.mul_le_mul_right k2 hM
  exact ((card_le_card hcover).trans (card_union_le _ _)).trans (Nat.add_le_add hAc hBc)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R2_H2_R1
