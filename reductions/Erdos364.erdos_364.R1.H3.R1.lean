import OMAReductions.R_Erdos364_erdos_364_R1

/-!
# Squarefree cube kernels and known bounded/cube-centered cases
For each powerful positive integer n, take the prime factors whose exponents
are odd as the squarefree cube kernel, and absorb the remaining even exponents
in a square. For the three consecutive numbers under consideration the kernels
are pairwise coprime. This yields simultaneous Diophantine equations.

H1: the bounded range certified by Mian and Siddique (arXiv:2609.25011).
H2: the cube-centered prime-kernel case, Chan 2025, INTEGERS 25 A7 Theorem 1.
H3: the complementary prime-square factor case, She, arXiv:2507.16828v3 Theorem 1.
H4: the unbounded remaining pair of squarefree-kernel equations.
-/
-- Credit: @chenran818

namespace OMA.R_Erdos364_erdos_364_R1_H3_R1

open Finset

private theorem powerful_decomp {n : ℕ} (h0 : n ≠ 0) (h : Nat.Powerful n) :
    ∃ a b : ℕ, Squarefree b ∧ n = a^2*b^3 := by
  let a := ∏ p ∈ n.primeFactors, p ^ ((n.factorization p - 3*(n.factorization p % 2))/2)
  let b := ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p % 2 = 1), p
  refine ⟨a,b,?_,?_⟩
  · dsimp [b]
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).squarefree)
    simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mpr hpq
  · calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization h0
      _ = a^2*b^3 := by
        dsimp [a,b]
        rw [Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        have htwo : 2 ≤ n.factorization p :=
          ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization h0).mp (h p hp)
        by_cases ho : n.factorization p % 2 = 1
        · rw [if_pos ho, ← pow_mul, ← pow_add]
          congr 1
          omega
        · rw [if_neg ho, one_pow, mul_one, ← pow_mul]
          congr 1
          omega

private theorem kernel_dvd (a b : ℕ) : b ∣ a^2*b^3 :=
  dvd_trans (dvd_pow_self b (by decide : 3 ≠ 0)) (dvd_mul_left _ _)

/-- Bounded verification, strict bound as in the published certified result. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 100000000000000 →
    ¬ (Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2))

/-- Chan's cube-centered case. -/
def H2 : Prop :=
  ∀ x p q y z : ℕ, p.Prime → q.Prime → 0 < x → 0 < y → 0 < z →
    x^3 = p^3*y^2+1 → x^3+1 = q^3*z^2 → False

/-- The prime-square times cube case of She (arXiv:2507.16828v3). -/
def H3 : Prop :=
  ∀ x p q y z : ℕ, p.Prime → q.Prime → 0 < x → 0 < y → 0 < z →
    x^3 = p^2*y^3+1 → x^3+1 = q^2*z^3 → False

/-- The residual simultaneous Diophantine equations with disjoint squarefree
cube kernels and outside the two established cube-centered regimes. -/
def H4 : Prop :=
  ∀ a b c d e f : ℕ, 0 < a → 0 < c → 0 < e →
    Squarefree b → Squarefree d → Squarefree f →
    b.Coprime d → d.Coprime f → b.Coprime f →
    100000000000000 ≤ a^2*b^3 →
    (a^2*b^3 % 36 = 7 ∨ a^2*b^3 % 36 = 27 ∨ a^2*b^3 % 36 = 35) →
    a^2*b^3+1 = c^2*d^3 → c^2*d^3+1 = e^2*f^3 →
    (∀ x : ℕ, c^2*d^3 = x^3 →
      ¬ (b.Prime ∧ f.Prime) ∧ ¬ (a.Prime ∧ e.Prime)) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos364_erdos_364_R1.H3 := by
  intro h1 h2 h3 h4 n hn ⟨hn0,hn1,hn2⟩
  by_cases hbnd : n < 100000000000000
  · exact h1 n hbnd ⟨hn0,hn1,hn2⟩
  have hnpos : 0 < n := by omega
  obtain ⟨a,b,hbs,ha⟩ := powerful_decomp (by omega : n ≠ 0) hn0
  obtain ⟨c,d,hds,hc⟩ := powerful_decomp (by omega : n+1 ≠ 0) hn1
  obtain ⟨e,f,hfs,he⟩ := powerful_decomp (by omega : n+2 ≠ 0) hn2
  have hap : 0 < a := by
    by_contra! h
    have hz : a = 0 := by omega
    simp [hz] at ha
    omega
  have hcp : 0 < c := by
    by_contra! h
    have hz : c = 0 := by omega
    simp [hz] at hc
  have hep : 0 < e := by
    by_contra! h
    have hz : e = 0 := by omega
    simp [hz] at he
  have hbn : b ∣ n := ha ▸ kernel_dvd a b
  have hdn : d ∣ n+1 := hc ▸ kernel_dvd c d
  have hfn : f ∣ n+2 := he ▸ kernel_dvd e f
  have hnd : n.Coprime (n+1) := by
    rw [Nat.add_comm, Nat.coprime_add_self_right]
    simp
  have hdf : (n+1).Coprime (n+2) := by
    rw [show n+2=1+(n+1) by omega,Nat.coprime_add_self_right]
    simp
  have hnf : n.Coprime (n+2) := by
    rw [Nat.add_comm, Nat.coprime_add_self_right]
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    rintro ⟨k,hk⟩
    omega
  have hrest : ∀ x : ℕ, c^2*d^3 = x^3 →
      ¬ (b.Prime ∧ f.Prime) ∧ ¬ (a.Prime ∧ e.Prime) := by
    intro x hx
    have hxpos : 0 < x := by
      by_contra! h
      have hz : x = 0 := by omega
      have : x^3 = n+1 := hx.symm.trans hc.symm
      simp [hz] at this
    constructor
    · rintro ⟨hb,hf⟩
      have hleft : x^3 = a^2*b^3+1 := by omega
      have hright : x^3+1 = e^2*f^3 := by omega
      exact h2 x b f a e hb hf hxpos hap hep
        (by simpa [mul_comm] using hleft) (by simpa [mul_comm] using hright)
    · rintro ⟨ha',he'⟩
      exact h3 x a e b f ha' he' hxpos (Nat.pos_of_ne_zero hbs.ne_zero)
        (Nat.pos_of_ne_zero hfs.ne_zero) (by omega) (by omega)
  exact h4 a b c d e f hap hcp hep hbs hds hfs
    (hnd.of_dvd hbn hdn) (hdf.of_dvd hdn hfn) (hnf.of_dvd hbn hfn)
    (by omega) (by omega) (by omega) (by omega) hrest

end OMA.R_Erdos364_erdos_364_R1_H3_R1
