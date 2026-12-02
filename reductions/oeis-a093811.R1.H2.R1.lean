import OMAReductions.R_oeis_a093811_R1

-- Credit: @chenran818
namespace OMA.R_oeis_a093811_R1_H2_R1
open OMA.S_oeis_a093811 Finset

/-- A uniform explicit divisor bound, sharing the local exponent estimate
in the parent but using only the six prime numbers below sixteen. -/
private theorem divisor_bound (n : ℕ) (hn : 0 < n) :
    n.divisors.card^4 ≤ 10^15*n := by
  let S := n.primeFactors
  have hlocal (p : ℕ) (hp : p ∈ S) (e : ℕ) :
      (e+1)^4 ≤ (if p < 16 then 256 else 1)*p^e := by
    by_cases hsmall : p < 16
    · rw [if_pos hsmall]
      have hpart : e+1 ≤ 4*(e/4+1) := by omega
      have hlin := hpart.trans (Nat.mul_le_mul_left 4 (e/4).lt_two_pow_self)
      calc
        (e+1)^4 ≤ (4*2^(e/4))^4 := Nat.pow_le_pow_left hlin 4
        _ = 256*2^(e/4*4) := by rw [mul_pow,pow_mul]; rfl
        _ ≤ 256*2^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _)
    · rw [if_neg hsmall,one_mul]
      calc
        (e+1)^4 ≤ (2^e)^4 := Nat.pow_le_pow_left e.lt_two_pow_self 4
        _ = 16^e := by rw [← pow_mul,show e*4=4*e by omega,pow_mul]; rfl
        _ ≤ p^e := Nat.pow_le_pow_left (by omega) _
  have hcard : (S.filter (· < 16)).card ≤ 6 := by
    have hsub : S.filter (· < 16) ⊆ ({2,3,5,7,11,13} : Finset ℕ) := by
      intro p hp
      obtain ⟨hP,hsmall⟩ := mem_filter.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hP
      interval_cases p <;> (try norm_num at hprime) <;> decide
    exact (card_le_card hsub).trans_eq (by decide)
  rw [Nat.card_divisors hn.ne', ← prod_pow]
  calc
    _ ≤ ∏ p ∈ S, (if p < 16 then 256 else 1)*p^(n.factorization p) :=
      prod_le_prod' fun p hp => hlocal p hp _
    _ = (∏ p ∈ S, if p < 16 then 256 else 1)*n := by
      rw [prod_mul_distrib]
      exact congrArg (_ * ·) (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    _ = 256^(S.filter (· < 16)).card*n := by rw [← Finset.prod_filter, Finset.prod_const]
    _ ≤ 256^6*n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcard)
    _ ≤ 10^15*n := Nat.mul_le_mul_right _ (by decide)

/-- Above the explicit exponent threshold, the discarded small divisors
contribute strictly less than one unit in the normalization. -/
private theorem tail_bound {k m : ℕ} (hk : 60 ≤ k) (hm : 0 < m) (hmk : m < 10^k) :
    (∑ d ∈ m.divisors.filter (fun d => ¬ m/d < 10^(6*(k/12))),
      (Nat.digits 10 d).prod) < 9^(k-2) := by
  let l := k/12
  let a := 6*l
  have hl : 5 ≤ l := by dsimp [l]; omega
  have hk' : k ≤ 12*l+12 := by dsimp [l]; omega
  have ha : a ≤ k := by dsimp [a,l]; omega
  have ha2 : 2 ≤ a := by dsimp [a]; omega
  have hτ : m.divisors.card ≤ 10^(7+3*l) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      m.divisors.card^4 ≤ 10^15*m := divisor_bound m hm
      _ ≤ 10^15*10^k := Nat.mul_le_mul_left _ hmk.le
      _ = 10^(15+k) := by rw [pow_add]
      _ ≤ 10^((7+3*l)*4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (10^(7+3*l))^4 := by rw [pow_mul]
  have h100 : 100*m.divisors.card ≤ 9^a := by
    calc
      100*m.divisors.card ≤ 100*10^(7+3*l) := Nat.mul_le_mul_left _ hτ
      _ = 10^(2+(7+3*l)) := (pow_add 10 2 (7+3*l)).symm
      _ = 10^(9+3*l) := by congr 1; omega
      _ ≤ 10^(5*l) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (10^5)^l := by rw [pow_mul]
      _ ≤ (9^6)^l := Nat.pow_le_pow_left (by decide) _
      _ = 9^a := by rw [← pow_mul]
  have hτ' : m.divisors.card < 9^(a-2) := by
    by_contra! hh
    have hpos : 0 < 9^(a-2) := by positivity
    have he : 9^a = 81*9^(a-2) := calc
      9^a = 9^(2+(a-2)) := by congr 1; omega
      _ = 81*9^(a-2) := pow_add 9 2 (a-2)
    rw [he] at h100
    omega
  have hsum : (∑ d ∈ m.divisors.filter (fun d => ¬ m/d < 10^a),
      (Nat.digits 10 d).prod) ≤ m.divisors.card*9^(k-a) := by
    refine (Finset.sum_le_card_nsmul _ _ (9^(k-a)) ?_).trans ?_
    · intro d hd
      obtain ⟨hdiv,hco⟩ := mem_filter.mp hd
      have hpos := Nat.pos_of_mem_divisors hdiv
      have hdvd := (Nat.mem_divisors.mp hdiv).1
      have hmul : d*10^a < 10^(k-a)*10^a := calc
        d*10^a ≤ d*(m/d) := Nat.mul_le_mul_left _ (by omega)
        _ = m := Nat.mul_div_cancel' hdvd
        _ < 10^k := hmk
        _ = 10^(k-a)*10^a := by rw [←pow_add,Nat.sub_add_cancel ha]
      have hdlt : d < 10^(k-a) := (Nat.mul_lt_mul_right (by positivity)).mp hmul
      have hlen : (Nat.digits 10 d).length ≤ k-a := by
        by_contra! h
        have h1 : 10^(k-a+1) ≤ 10^(Nat.digits 10 d).length :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h2 := Nat.base_pow_length_digits_le 10 d (by decide) hpos.ne'
        have h3 : 10*d < 10*10^(k-a) := Nat.mul_lt_mul_of_pos_left hdlt (by decide)
        rw [pow_succ,Nat.mul_comm (10^(k-a)) 10] at h1
        omega
      calc
        (Nat.digits 10 d).prod ≤ 9^(Nat.digits 10 d).length :=
          List.prod_le_pow_card _ _ fun z hz =>
            Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hz)
        _ ≤ 9^(k-a) := Nat.pow_le_pow_right (by decide) hlen
    · simp only [nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  calc
    _ ≤ m.divisors.card*9^(k-a) := hsum
    _ < 9^(a-2)*9^(k-a) := Nat.mul_lt_mul_of_pos_right hτ' (by positivity)
    _ = 9^(k-2) := by rw [←pow_add,show a-2+(k-a)=k-2 by omega]

/-- It remains to bound only the large divisors (small cofactor) uniformly.
A margin of one unit of 9^(k-2) suffices for the discarded tail. -/
def H1 : Prop :=
  ∀ k m : ℕ, 60 ≤ k → 0 < m → m < 10^k-4 →
    (∑ d ∈ m.divisors.filter (fun d => m/d < 10^(6*(k/12))),
      (Nat.digits 10 d).prod) ≤ 93*9^(k-2)

/-- The remaining finite range of exponents. -/
def H2 : Prop := ∀ k : ℕ, 2 < k → k < 60 → recordAt (10^k-4)

theorem main : H1 → H2 → OMA.R_oeis_a093811_R1.H2 := by
  intro hsmall hfinite k hk
  by_cases hs : k < 60
  · exact hfinite k hk hs
  have h60 : 60 ≤ k := by omega
  have hten : 10 ≤ 10^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ k)
  refine ⟨by omega,?_⟩
  intro m hm hmk
  have hmk' : m < 10^k := by omega
  have hlow : 94*9^(k-2) ≤ digitProductSum (10^k-4) := by
    have h := Digit93811.four_split (k-2)
    dsimp only at h
    rw [show k-2+2=k by omega] at h
    omega
  have hhead := hsmall k m h60 hm hmk
  have htail := tail_bound h60 hm hmk'
  have hsplit := sum_filter_add_sum_filter_not m.divisors
    (fun d => m/d < 10^(6*(k/12))) (fun d => (Nat.digits 10 d).prod)
  change _ = digitProductSum m at hsplit
  omega

end OMA.R_oeis_a093811_R1_H2_R1
