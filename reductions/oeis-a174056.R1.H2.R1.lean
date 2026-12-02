import OMAReductions.R_oeis_a174056_R1

/-!
Separate coincidences of the two exponents, a summand equal to seven,
and genuinely distinct larger exponents. The first part is a simultaneous
Fermat and double-Mersenne primality problem. The second is a one-variable
prime problem with further elementary congruence restrictions.
-/
namespace OMA.R_oeis_a174056_R1_H2_R1

private theorem periodic {a m d e : ℕ} (h : (a : ZMod m)^d = 1) :
    (a : ZMod m)^e = (a : ZMod m)^(e%d) := by
  conv_lhs => rw [show e=d*(e/d)+e%d from by
    rw [Nat.add_comm]
    exact (Nat.mod_add_div e d).symm, pow_add, pow_mul, h, one_pow, one_mul]

private theorem small_exponent_sieve {e : ℕ} (he : 7 < e) (hp : (2^e+9).Prime) :
    e%8 ≠ 3 ∧ e%10 ≠ 1 := by
  have lower : 16 ≤ (2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 4 ≤ e)
  constructor
  · intro h
    have hpow := periodic (a:=2) (m:=17) (d:=8) (e:=e) (by decide)
    rw [h] at hpow
    norm_num at hpow
    have hd : 17 ∣ 2^e+9 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      push_cast
      rw [hpow]
      decide)
    rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
  · intro h
    have hpow := periodic (a:=2) (m:=11) (d:=10) (e:=e) (by decide)
    rw [h] at hpow
    norm_num at hpow
    have hd : 11 ∣ 2^e+9 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      push_cast
      rw [hpow]
      decide)
    rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega

private theorem diagonal (h : ∀ r : ℕ, 11 ≤ r → r.Prime → (mersenne (mersenne r)).Prime → ¬ (Nat.fermatNumber r).Prime) {i : ℕ} (hi : 2 < i) (hm : (mersenne i).Prime)
    (hp : (2^i+2^i+1).Prime) : i=3 ∨ i=7 := by
  have he : 2^i+2^i+1 = 2^(i+1)+1 := by rw [pow_succ]; ring
  rw [he] at hp
  obtain ⟨r, hr⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < (2:ℕ)) (by omega : i+1 ≠ 0) hp
  have hi' : i = mersenne r := by unfold mersenne; omega
  have hf : (Nat.fermatNumber r).Prime := by
    unfold Nat.fermatNumber
    rwa [← hr]
  have hpr : r.Prime := by
    rw [hi'] at hm
    exact hm.of_mersenne.of_mersenne
  have hn : r < 11 := by
    by_contra! hr11
    exact h r hr11 hpr (hi' ▸ hm) hf
  interval_cases r <;> first | (norm_num at hr; omega) | norm_num at hpr
  · have hd : 641 ∣ Nat.fermatNumber 5 := by decide +kernel
    rcases (Nat.dvd_prime hf).mp hd with h | h <;> norm_num [Nat.fermatNumber] at h
  · have hd : 59649589127497217 ∣ Nat.fermatNumber 7 := by decide +kernel
    rcases (Nat.dvd_prime hf).mp hd with h | h <;> norm_num [Nat.fermatNumber] at h

private theorem with_three (h : ∀ e : ℕ, 7 < e → (mersenne e).Prime → e % 8 ≠ 3 → e % 10 ≠ 1 → ¬ (2^e+9).Prime) {e : ℕ} (he : 3 < e)
    (hm : (mersenne e).Prime) (hp : (2^e+9).Prime) :
    e=5 ∨ e=7 := by
  by_cases hl : e ≤ 7
  · have hp' := hm.of_mersenne
    interval_cases e <;> first | omega | norm_num at hp'
  · obtain ⟨h8,h10⟩ := small_exponent_sieve (by omega) hp
    exact False.elim (h e (by omega) hm h8 h10 hp)

/-- No simultaneous Fermat prime and double Mersenne prime beyond the
small Fermat indices. The index must itself be prime. -/
def H1 : Prop := ∀ r : ℕ, 11 ≤ r → r.Prime →
    (mersenne (mersenne r)).Prime → ¬ (Nat.fermatNumber r).Prime

/-- Remaining prime candidates with one of the Mersenne exponents equal
to three, after checking the small values and two fixed divisors. -/
def H2 : Prop := ∀ e : ℕ, 7 < e → (mersenne e).Prime →
    e % 8 ≠ 3 → e % 10 ≠ 1 → ¬ (2^e+9).Prime

/-- Distinct larger exponents; the two known representations are excluded. -/
def H3 : Prop := ∀ i j : ℕ, 3 < i → i < j → (mersenne i).Prime →
    (mersenne j).Prime → i%3=j%3 →
    (i,j) ≠ (7,31) → (i,j) ≠ (89,107) → ¬ (2^i+2^j+1).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a174056_R1.H2 := by
  intro h₁ h₂ h₃
  have ordered : ∀ i j : ℕ, 2 < i → i ≤ j → (mersenne i).Prime → (mersenne j).Prime →
      (i=3 ∨ j=3 ∨ i%3=j%3) → (2^i+2^j+1).Prime →
      2^i+2^j+1 ∈ ({17,41,137,257,2147483777,162259895799233006081715459850241} : Set ℕ) := by
    intro i j hi hij hm hn hr hp
    by_cases eq : i=j
    · subst j
      rcases diagonal h₁ hi hm hp with rfl | rfl <;> norm_num
    by_cases hi3 : i=3
    · subst i
      have h : (2^j+9).Prime := by convert hp using 1 <;> ring
      rcases with_three h₂ (by omega) hn h with rfl | rfl <;> norm_num
    · have hres : i%3=j%3 := by omega
      by_cases h731 : (i,j)=(7,31)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h731
        norm_num
      by_cases h89107 : (i,j)=(89,107)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h89107
        norm_num
      exact False.elim (h₃ i j (by omega) (by omega) hm hn hres h731 h89107 hp)
  intro i j hi hj hm hn hr hp
  by_cases h : i ≤ j
  · exact ordered i j hi h hm hn hr hp
  · rw [Nat.add_comm (2^i) (2^j)] at hp ⊢
    exact ordered j i hj (by omega) hn hm (by omega) hp

end OMA.R_oeis_a174056_R1_H2_R1

