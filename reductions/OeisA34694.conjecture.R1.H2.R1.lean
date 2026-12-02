import OMAReductions.R_OeisA34694_conjecture_R1

/-! Remove every modulus with exactly one factor of two from the unbounded problem:
the set of eligible primes for an odd modulus m>1 is identical to that for 2m. -/
-- Credit: @chenran818

namespace OMA.R_OeisA34694_conjecture_R1_H2_R1

private theorem odd_double (m : ℕ) (hm : 1 < m) (ho : Odd m) :
    OeisA34694.a (2*m) = OeisA34694.a m := by
  unfold OeisA34694.a
  congr 1
  ext p
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp,hd⟩
    exact ⟨hp,dvd_trans (dvd_mul_left m 2) hd⟩
  · rintro ⟨hp,hd⟩
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      change m ∣ 1 at hd
      exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide) hd)
    have hodd := hp.odd_of_ne_two hp2
    have htwo : 2 ∣ p-1 := by
      rcases hodd with ⟨k,hk⟩
      exact ⟨k,by omega⟩
    have hc := Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat
    exact ⟨hp,hc.mul_dvd_of_dvd_of_dvd htwo hd⟩

/-- Odd moduli alone. The slightly lower cutoff accounts for doubling a modulus
between 5001 and 10000 to reach the target range. -/
def H1 : Prop := ∀ m : ℕ, 5000 < m → Odd m → OeisA34694.a m < m^2

/-- Moduli divisible by four: the other unbounded case, with no v₂=1 moduli. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → 4 ∣ n → OeisA34694.a n < n^2

theorem main : H1 → H2 → OMA.R_OeisA34694_conjecture_R1.H2 := by
  intro h1 h2 n hn
  by_cases h4 : 4 ∣ n
  · exact h2 n hn h4
  by_cases he : 2 ∣ n
  · obtain ⟨m,rfl⟩ := he
    have hm : 5000 < m := by omega
    have hmo : Odd m := by
      refine ⟨m/2,?_⟩
      by_contra h
      apply h4
      exact ⟨m/2,by omega⟩
    rw [odd_double m (by omega) hmo]
    have h := h1 m hm hmo
    nlinarith
  · have hno : Odd n := by
      refine ⟨n/2,?_⟩
      by_contra h
      apply he
      exact ⟨n/2,by omega⟩
    exact h1 n (by omega) hno

end OMA.R_OeisA34694_conjecture_R1_H2_R1
