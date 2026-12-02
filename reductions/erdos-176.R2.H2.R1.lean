import OMAReductions.R_erdos_176_R2

-- Credit: @chenran818
/-!
# Dyadic lengths suffice
Truncating a progression of length L between k and 2k costs at most L−k
in the absolute signed sum. Doubling the required accuracy suffices to
absorb the loss, and squaring the exponential base absorbs the larger
length. Thus it suffices to control sufficiently large powers-of-two
lengths; the finitely many short lengths follow from van der Waerden.
-/

namespace OMA.R_erdos_176_R2_H2_R1

private theorem dyadic_length (k : ℕ) (hk : 1 ≤ k) :
    ∃ j : ℕ, k ≤ 2^j ∧ 2^j ≤ 2*k := by
  refine ⟨Nat.clog 2 k, Nat.le_pow_clog (by decide) k, ?_⟩
  by_cases h : k = 1
  · simp [h]
  · have h' : 1 < k := by omega
    have hpos := Nat.clog_pos (by decide : 1 < 2) h'
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by decide) h'
    have heq : Nat.clog 2 k = (Nat.clog 2 k).pred + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
    calc
      2^Nat.clog 2 k = 2^((Nat.clog 2 k).pred) * 2 := by
        nth_rewrite 1 [heq]
        rw [pow_succ]
      _ ≤ 2*k := by omega

private theorem truncate (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (a d k L : ℕ) (hk : k ≤ L) :
    |∑ i ∈ Finset.range L, f (a+i*d)| ≤
      |∑ i ∈ Finset.range k, f (a+i*d)| + (L:ℤ) - k := by
  have hsplit : L = k + (L-k) := by omega
  have ht : |∑ i ∈ Finset.range (L-k), f (a+(k+i)*d)| ≤ ((L-k : ℕ) : ℤ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have he : ∀ i : ℕ, |f i| = 1 := by
      intro i
      rcases hf i with h | h <;> simp [h]
    simp [he]
  nth_rewrite 1 [hsplit]
  rw [Finset.sum_range_add]
  have htri := abs_add_le (∑ i ∈ Finset.range k, f (a+i*d)) (∑ i ∈ Finset.range (L-k), f (a+(k+i)*d))
  rw [Nat.cast_sub hk] at ht
  linarith

def H1 : Prop :=
  ∀ m : ℕ, ∃ C K : ℕ, 1 < C ∧ ∀ j : ℕ, K ≤ 2^j → ∀ N : ℕ, C^(2^j) ≤ N →
    ∀ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) →
      ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (2^j - 1)*d ≤ N ∧
        ((m : ℤ)+1)*(2:ℤ)^j ≤ ((m:ℤ)+2)*|∑ i ∈ Finset.range (2^j), f (a+i*d)|

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    ∀ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) →
      ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a+(k-1)*d ≤ N ∧
        ∃ b : ℤ, (b=1 ∨ b = -1) ∧ ∀ i < k, f (a+i*d)=b

theorem main : H1 → H2 → OMA.R_erdos_176_R2.H2 := by
  intro hdy hfin m
  obtain ⟨C,K,hC,hwin⟩ := hdy (2*m+2)
  obtain ⟨B,hB⟩ := hfin (K+1) (by omega)
  let D := max (C^2) B
  have hCD : C^2 ≤ D := le_max_left .. 
  have hD : 1 < D := by
    have h : C ≤ C^2 := Nat.le_self_pow (by decide) _
    omega
  refine ⟨D,hD,?_⟩
  intro k hk N hN f hf
  by_cases hlarge : K ≤ k
  · obtain ⟨j,hj,hj'⟩ := dyadic_length k hk
    have hpow : C^(2^j) ≤ N := by
      apply le_trans (Nat.pow_le_pow_right (by omega) hj')
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hCD k).trans hN
    obtain ⟨a,d,ha,hd,had,hdisc⟩ := hwin j (hlarge.trans hj) N hpow f hf
    refine ⟨a,d,ha,hd,?_,?_⟩
    · exact (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le_sub_right hj 1)) a).trans had
    · have htr := truncate f hf a d k (2^j) hj
      push_cast at htr hdisc
      have hl : ((2:ℤ)^j) ≤ 2*(k:ℤ) := by exact_mod_cast hj'
      nlinarith only [htr, hdisc, hl, show (0:ℤ) ≤ m by positivity,
        mul_le_mul_of_nonneg_left htr (show (0:ℤ) ≤ 2*(m:ℤ)+4 by positivity)]
  · have hBN : B ≤ N := (le_max_right ..).trans ((Nat.le_self_pow (by omega) D).trans hN)
    obtain ⟨a,d,ha,hd,had,b,hb,hconst⟩ := hB N hBN f hf
    have hk' : k ≤ K+1 := by omega
    refine ⟨a,d,ha,hd,?_,?_⟩
    · exact (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le_sub_right hk' 1)) a).trans had
    · have hs : (∑ i ∈ Finset.range k, f (a+i*d)) = (k:ℤ)*b := by
        calc
          (∑ i ∈ Finset.range k, f (a+i*d)) = ∑ _i ∈ Finset.range k, b := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hconst i ((Finset.mem_range.mp hi).trans_le hk')
          _ = (k:ℤ)*b := by simp [nsmul_eq_mul]
      rw [hs, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ k)]
      rcases hb with hb | hb <;> rw [hb] <;> norm_num <;> nlinarith

end OMA.R_erdos_176_R2_H2_R1
