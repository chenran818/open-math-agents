import OMAReductions.R_Erdos826_erdos_826_R1

-- Reduction of Erdos826.erdos_826.R1.H2; credit @chenran818
-- uses note #467773
-- Short-window insight credited to @sitrucp.

/-!
# Restricting to a short initial window of shifts
The short-window hypothesis can choose any one fixed exponent d≥2.
The independent global divisor-function subpower bound supplies a
constant depending on that exponent. If n≤k^d and k≥1, then n+k≤2k^d;
the global bound gives a uniform linear bound on the divisor product.
This reduces the universal shift condition to k^d<n, which can be as
short as any fixed positive power of n.
-/

namespace OMA.R_Erdos826_erdos_826_R1_H2_R1

def H1 : Prop :=
  ∃ d C : ℕ, 2 ≤ d ∧ 1 ≤ C ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k^d < n →
      (∏ p ∈ (n+k).primeFactors, ((n+k).factorization p+1)) ≤ C*k

def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ D : ℕ, 1 ≤ D ∧ ∀ t : ℕ, 0 < t →
    (∏ p ∈ t.primeFactors, (t.factorization p+1))^d ≤ D*t

theorem main : H1 → H2 → OMA.R_Erdos826_erdos_826_R1.H2 := by
  intro hshort hsub
  obtain ⟨d,C,hd,hC,h⟩ := hshort
  obtain ⟨D,hD,hpow⟩ := hsub d hd
  refine ⟨max C (2*D), by omega, ?_⟩
  intro N
  obtain ⟨n,hn,hwin⟩ := h N
  refine ⟨n,hn,?_⟩
  intro k hk
  by_cases hsmall : k^d < n
  · exact (hwin k hk hsmall).trans (Nat.mul_le_mul_right k (le_max_left ..))
  · let u := ∏ p ∈ (n+k).primeFactors, ((n+k).factorization p+1)
    have hd0 : d ≠ 0 := by omega
    have hnk : n+k ≤ 2*k^d := by
      have hh : k ≤ k^d := Nat.le_self_pow hd0 k
      omega
    have hu : u ≤ (2*D)*k := by
      apply (Nat.pow_le_pow_iff_left hd0).mp
      calc
        u^d ≤ D*(n+k) := hpow _ (by omega)
        _ ≤ D*(2*k^d) := Nat.mul_le_mul_left D hnk
        _ = (2*D)*k^d := by ring
        _ ≤ (2*D)^d*k^d := Nat.mul_le_mul_right _ (Nat.le_self_pow hd0 _)
        _ = ((2*D)*k)^d := by simp only [mul_pow]
    exact hu.trans (Nat.mul_le_mul_right k (le_max_right ..))

end OMA.R_Erdos826_erdos_826_R1_H2_R1
