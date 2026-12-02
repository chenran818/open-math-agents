import OMAReductions.R_oeis_a246699_R1
import Mathlib

/-!
# Larger periodic carry sieve
For each odd prime p the first three base-p borrows depend only on the residue
of n modulo p³(p−1), by Euler's theorem. Any two of them give a witness to the
parent. Retain only survivors for primes from 3 through 19, and separate odd
and even composite indices. The residual witnesses must lie beyond this sieve
(either p>19 or a fourth or later borrow).
-/
-- Credit: @chenran818

namespace OMA.R_oeis_a246699_R1_H2_R1

open Finset

private theorem period_cube (p n : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    2^n-1 ≡ 2^(n%(p^3*(p-1)))-1 [MOD p^3] := by
  let L := p^3*(p-1)
  change 2^n-1 ≡ 2^(n%L)-1 [MOD p^3]
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have heul := Nat.ModEq.pow_totient (hcop.pow_right 3)
  have hφ : (p^3).totient = p^2*(p-1) := by
    rw [Nat.totient_prime_pow hp (by decide : 0 < 3)]
  rw [hφ] at heul
  have hcycle : 2^L ≡ 1 [MOD p^3] := by
    have h := heul.pow p
    rw [← pow_mul] at h
    have hL : p^2*(p-1)*p = L := by dsimp [L]; ring
    rw [hL] at h
    simpa using h
  apply Nat.ModEq.sub_right Nat.one_le_two_pow Nat.one_le_two_pow
  have h := hcycle.pow (n/L)
  calc
    2^n = 2^(n%L)*(2^L)^(n/L) := by
      rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ ≡ 2^(n%L)*1^(n/L) [MOD p^3] := h.mul_left _
    _ = 2^(n%L) := by simp

private theorem transfer (p n i : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hi : i ≤ 3) :
    (2^(n%(p^3*(p-1)))-1)%(p^i) < (n%(p^3*(p-1)))%(p^i) ↔
      (2^n-1)%(p^i) < n%(p^i) := by
  have hh := (period_cube p n hp h3).of_dvd (Nat.pow_dvd_pow p hi)
  change (2^n-1)%(p^i) = (2^(n%(p^3*(p-1)))-1)%(p^i) at hh
  have hd : p^i ∣ p^3*(p-1) := (Nat.pow_dvd_pow p hi).trans (dvd_mul_right _ _)
  rw [Nat.mod_mod_of_dvd _ hd,← hh]

/-- Even indices surviving every two-borrow test among the first three positions
at primes 3 through 19. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, B < n → Squarefree n → ¬ n.Prime → Even n →
  (∀ p ∈ ({3,5} : Finset ℕ), let r := n%900
    r%p ≤ (2^r-1)%p ∨ r%(p^2) ≤ (2^r-1)%(p^2)) →
  (¬ ∃ p d : ℕ, p.Prime ∧ n < p ∧ d < n ∧ p^2 ∣ 2^n-1-d) →
  (¬ ∃ p i j : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ 19 ∧ 0 < i ∧ i < j ∧ j ≤ 3 ∧
    let r := n%(p^3*(p-1))
    (2^r-1)%(p^i) < r%(p^i) ∧ (2^r-1)%(p^j) < r%(p^j)) →
  ∃ p i j : ℕ, p.Prime ∧ p≤n ∧ 0 < i ∧ i < j ∧
    (2^n-1)%(p^i) < n%(p^i) ∧ (2^n-1)%(p^j) < n%(p^j)

/-- Odd indices surviving the same stronger periodic sieve. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, B < n → Squarefree n → ¬ n.Prime → Odd n →
  (∀ p ∈ ({3,5} : Finset ℕ), let r := n%900
    r%p ≤ (2^r-1)%p ∨ r%(p^2) ≤ (2^r-1)%(p^2)) →
  (¬ ∃ p d : ℕ, p.Prime ∧ n < p ∧ d < n ∧ p^2 ∣ 2^n-1-d) →
  (¬ ∃ p i j : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ 19 ∧ 0 < i ∧ i < j ∧ j ≤ 3 ∧
    let r := n%(p^3*(p-1))
    (2^r-1)%(p^i) < r%(p^i) ∧ (2^r-1)%(p^j) < r%(p^j)) →
  ∃ p i j : ℕ, p.Prime ∧ p≤n ∧ 0 < i ∧ i < j ∧
    (2^n-1)%(p^i) < n%(p^i) ∧ (2^n-1)%(p^j) < n%(p^j)

theorem main : H1 → H2 → OMA.R_oeis_a246699_R1.H2 := by
  rintro ⟨B,hb⟩ ⟨C,hc⟩
  refine ⟨max (max B C) 19, ?_⟩
  intro n hn hsq hnp h35 hlarge
  by_cases hs : ∃ p i j : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ 19 ∧ 0 < i ∧ i < j ∧ j ≤ 3 ∧
      let r := n%(p^3*(p-1))
      (2^r-1)%(p^i) < r%(p^i) ∧ (2^r-1)%(p^j) < r%(p^j)
  · obtain ⟨p,i,j,hp,h3,h19,hi,hij,hj,hbi,hbj⟩ := hs
    exact ⟨p,i,j,hp,by omega,hi,hij,
      (transfer p n i hp h3 (by omega)).mp hbi,(transfer p n j hp h3 hj).mp hbj⟩
  · rcases Nat.even_or_odd n with he | ho
    · exact hb n (by omega) hsq hnp he h35 hlarge hs
    · exact hc n (by omega) hsq hnp ho h35 hlarge hs

end OMA.R_oeis_a246699_R1_H2_R1
