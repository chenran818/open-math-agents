import OMAReductions.R_mse_3534503_R1

-- Credit: @chenran818
/-!
# Cyclotomic prime-support closure

For each prime p in the base b, choose an odd prime ℓ dividing
2 v_p(b)+1. The ℓ-term geometric sum at p divides σ(b²).
Consequently a hypothetical σ(b²) | b^(2m) forces all prime factors of
that sum into the finite set of primes dividing b. This eliminates
the variable exponents and the arbitrary power m from the residual
problem: no nonempty finite set of odd primes can admit such a
closed choice of odd prime cyclotomic lengths at every member.
-/

namespace OMA.R_mse_3534503_R1_H2_R1

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ b p : ℕ, 1 < b → p ∈ b.primeFactors →
    ∃ l : ℕ, l.Prime ∧ l % 2 = 1 ∧ (∑ i ∈ Finset.range l, p^i) ∣ σ 1 (b^2)

def H2 : Prop :=
  ∀ S : Finset ℕ, S.Nonempty → (∀ p ∈ S, p.Prime ∧ p % 2 = 1) →
    ∃ p ∈ S, ∀ l : ℕ, l.Prime → l % 2 = 1 →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range l, p^i) ∧ q ∉ S

theorem main : H1 → H2 → OMA.R_mse_3534503_R1.H2 := by
  intro h1 h2 k hk _hclosure m hd
  let b := 2*k+1
  have hb : 1 < b := by dsimp [b]; omega
  have hbn : b ≠ 0 := by omega
  have hnon : b.primeFactors.Nonempty := by
    exact ⟨b.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, hbn⟩⟩
  have hS : ∀ p ∈ b.primeFactors, p.Prime ∧ p % 2 = 1 := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    refine ⟨hp', ?_⟩
    rcases hp'.eq_two_or_odd with h | h
    · subst p
      have hdiv : 2 ∣ b := Nat.dvd_of_mem_primeFactors hp
      have hmod := Nat.mod_eq_zero_of_dvd hdiv
      dsimp [b] at hmod
      omega
    · exact h
  obtain ⟨p,hp,hout⟩ := h2 b.primeFactors hnon hS
  obtain ⟨l,hl,hlo,hs⟩ := h1 b p hb hp
  obtain ⟨q,hq,hqd,hqnot⟩ := hout l hl hlo
  have hqd' : q ∣ (b^2)^m := hqd.trans (hs.trans hd)
  have hqb : q ∣ b := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hqd')
  exact hqnot (Nat.mem_primeFactors.mpr ⟨hq,hqb,hbn⟩)

end OMA.R_mse_3534503_R1_H2_R1
