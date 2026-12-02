import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1
import Mathlib

/-!
Use the even-lag version of the one-sided van der Corput inequality.
It suffices to bound the real part of the correlations from above, and
only at even lags, without estimating their imaginary parts or absolute
values. The exact correlation frequency is
h*(3^(2*r)-2^(2*r))/2^(2*r) -- the dyadic denominator is essential.
The integer numerator factor is always divisible by 5, and is also
divisible by 13 when r is even. We separate the even-index and odd-index
correlation orbits, both of base 9/4 but with distinct initial scales.
The finite Cauchy-Schwarz proof uses only bounded endpoint errors and
one-sided estimates on the off-diagonal entries. Inspired by the
corrected even-lag observation in @ordinarybob's notes #640790/#640897.
-/
namespace OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R3
open Filter Finset Complex
open scoped Topology BigOperators ComplexConjugate

lemma shift_difference {E : Type*} [NormedAddCommGroup E] (u : ℕ→E)
    (hb : ∀ n, ‖u n‖≤1) (N a : ℕ) :
    ‖(∑ m∈range N,u (m+a))-(∑ m∈range N,u m)‖≤2*(a:ℝ) := by
  have h₁ := sum_range_add u a N
  have h₂ := sum_range_add u N a
  rw [Nat.add_comm a N] at h₁
  have heq : (∑ m∈range N,u (m+a))-(∑ m∈range N,u m) =
      (∑ m∈range a,u (N+m))-(∑ m∈range a,u m) := by
    have hcomm : (∑ m∈range N,u (m+a)) = ∑ m∈range N,u (a+m) := by
      apply sum_congr rfl
      intro m _
      rw [Nat.add_comm m a]
    rw [hcomm]
    calc
      _ = ((∑ m∈range a,u m)+∑ m∈range N,u (a+m)) -
          ((∑ m∈range a,u m)+(∑ m∈range N,u m)) := by abel
      _ = _ := by rw [← h₁,h₂]; abel
  have hnorm (b : ℕ) : ‖∑ m∈range a,u (b+m)‖≤a := calc
    _ ≤ ∑ m∈range a,‖u (b+m)‖ := norm_sum_le _ _
    _ ≤ ∑ _m∈range a,(1:ℝ) := sum_le_sum fun m _ => hb _
    _ = a := by simp
  rw [heq]
  calc
    _ ≤ ‖∑ m∈range a,u (N+m)‖+‖∑ m∈range a,u m‖ := norm_sub_le _ _
    _ ≤ (a:ℝ)+a := add_le_add (hnorm N) (by simpa using hnorm 0)
    _ = 2*a := by ring

lemma re_corr_bound (u : ℕ→ℂ) (hu : ∀ n, ‖u n‖=1) (r m : ℕ) :
    ‖(u (m+2*r)*conj (u m)).re‖≤1 := by
  calc
    _ ≤ ‖u (m+2*r)*conj (u m)‖ := Complex.abs_re_le_norm _
    _ = 1 := by simp [hu]

lemma corr_symm (x y : ℂ) : (x*conj y).re=(y*conj x).re := by
  simp [Complex.mul_re]
  ring

lemma corr_diag (x : ℂ) (hx : ‖x‖=1) : (x*conj x).re=1 := by
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,hx]
  norm_num

lemma shifted_corr (u : ℕ→ℂ) (hu : ∀ m, ‖u m‖=1)
    (hc : ∀ r : ℕ, 0<r → ∀ d : ℝ, 0<d →
      ∀ᶠ N : ℕ in atTop, ∑ m∈range N,(u (m+2*r)*conj (u m)).re ≤ d*N)
    (j k : ℕ) (hne : j≠k) (d : ℝ) (hd : 0<d) :
    ∀ᶠ N : ℕ in atTop, ∑ m∈range N,(u (m+2*j)*conj (u (m+2*k))).re ≤ d*N := by
  have forward (j k : ℕ) (hjk : k<j) :
      ∀ᶠ N : ℕ in atTop, ∑ m∈range N,(u (m+2*j)*conj (u (m+2*k))).re ≤ d*N := by
    let v (m : ℕ) := (u (m+2*(j-k))*conj (u m)).re
    have hv := hc (j-k) (by omega) (d/2) (by positivity)
    change ∀ᶠ N : ℕ in atTop, ∑ m∈range N,v m ≤ (d/2)*N at hv
    obtain ⟨K,hK⟩ := exists_nat_gt (8*(k:ℝ)/d)
    filter_upwards [hv,eventually_ge_atTop K] with N hN hNK
    have hshift := shift_difference v (re_corr_bound u hu _) N (2*k)
    rw [Real.norm_eq_abs] at hshift
    have hle := (abs_le.mp hshift).2
    have hsum : (∑ m∈range N,(u (m+2*j)*conj (u (m+2*k))).re) =
        ∑ m∈range N,v (m+2*k) := by
      apply sum_congr rfl
      intro m _
      dsimp [v]
      rw [show m+2*k+2*(j-k)=m+2*j by omega]
    rw [hsum]
    have hn : (8*(k:ℝ)/d) < N := hK.trans_le (by exact_mod_cast hNK)
    have hk := (div_lt_iff₀ hd).mp hn
    push_cast at hle
    nlinarith
  rcases lt_or_gt_of_ne hne with hjk|hjk
  · filter_upwards [forward k j hjk] with N hN
    simpa only [corr_symm (u (_+2*j)) (u (_+2*k))] using hN
  · exact forward j k hjk

lemma norm_square_sum (s : Finset ℕ) (u : ℕ→ℂ) :
    ‖∑ i∈s,u i‖^2 = ∑ i∈s,∑ j∈s,(u i * conj (u j)).re := by
  calc
    _ = ((∑ i∈s,u i)*conj (∑ i∈s,u i)).re := by
      rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    _ = _ := by simp only [map_sum, sum_mul, mul_sum, Complex.re_sum]; rw [sum_comm]

lemma one_sided_vdc (u : ℕ→ℂ) (hu : ∀ m, ‖u m‖=1)
    (hc : ∀ r : ℕ, 0<r → ∀ d : ℝ, 0<d →
      ∀ᶠ N : ℕ in atTop, ∑ m∈range N,(u (m+2*r)*conj (u m)).re ≤ d*N) :
    Tendsto (fun N : ℕ => (∑ m∈range N,u m)/(N:ℂ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro e he
  let d := e^2/16
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/d)
  have hJR : 0<(J:ℝ) := (by positivity : 0<1/d).trans hJ
  have hJpos : 0<J := by exact_mod_cast hJR
  have hJinv : 1/(J:ℝ)<d := by
    apply (div_lt_iff₀ hJR).mpr
    have hh := (div_lt_iff₀ hd).mp hJ
    linarith
  have hev : ∀ᶠ N : ℕ in atTop, ∀ j∈range J, ∀ k∈range J, j≠k →
      ∑ m∈range N,(u (m+2*j)*conj (u (m+2*k))).re ≤ d*N := by
    apply (eventually_all_finset (range J)).mpr
    intro j hj
    apply (eventually_all_finset (range J)).mpr
    intro k hk
    by_cases hne : j≠k
    · exact (shifted_corr u hu hc j k hne d hd).mono fun N hN _ => hN
    · exact Filter.Eventually.of_forall fun N h => (hne h).elim
  obtain ⟨M,hM⟩ := eventually_atTop.mp hev
  obtain ⟨K,hK⟩ := exists_nat_gt (8*(J:ℝ)/e)
  refine ⟨max M (K+1),fun N hN => ?_⟩
  have hNM := hM N ((le_max_left _ _).trans hN)
  have hNK : K+1≤N := (le_max_right _ _).trans hN
  have hNpos : 0<N := by omega
  have hNR : 0<(N:ℝ) := by exact_mod_cast hNpos
  have hJC : (J:ℂ)≠0 := by exact_mod_cast hJpos.ne'
  have hNC : (N:ℂ)≠0 := by exact_mod_cast hNpos.ne'
  let S : ℂ := ∑ m∈range N,u m
  let B : ℂ := ∑ m∈range N,∑ j∈range J,u (m+2*j)
  have hBswap : B=∑ j∈range J,∑ m∈range N,u (m+2*j) := sum_comm
  have hdiff : ‖B-(J:ℂ)*S‖≤4*(J:ℝ)^2 := by
    rw [hBswap,show (J:ℂ)*S = ∑ _j∈range J,S by simp,
      ← sum_sub_distrib]
    calc
      _ ≤ ∑ j∈range J,‖(∑ m∈range N,u (m+2*j))-S‖ := norm_sum_le _ _
      _ ≤ ∑ j∈range J,(4*(J:ℝ)) := sum_le_sum fun j hj => by
        have h := shift_difference u (fun m => (hu m).le) N (2*j)
        have hjR : (j:ℝ)≤J := by exact_mod_cast (mem_range.mp hj).le
        dsimp [S]
        push_cast at h
        linarith
      _ = 4*(J:ℝ)^2 := by simp; ring
  have hpair (j : ℕ) (hj : j∈range J) :
      ∑ k∈range J,∑ m∈range N,(u (m+2*j)*conj (u (m+2*k))).re ≤
        (N:ℝ)+(J:ℝ)*d*N := by
    let f (k : ℕ) := ∑ m∈range N,(u (m+2*j)*conj (u (m+2*k))).re
    have hdiag : f j = N := by
      dsimp [f]
      simp only [corr_diag _ (hu _),sum_const,card_range,nsmul_eq_mul,mul_one]
    have hle : ∑ k∈(range J).erase j,f k ≤ (J:ℝ)*d*N := calc
      _ ≤ ∑ _k∈(range J).erase j,d*(N:ℝ) := sum_le_sum fun k hk => by
        have hh := mem_erase.mp hk
        exact hNM j hj k hh.2 hh.1.symm
      _ = (((range J).erase j).card:ℝ)*(d*N) := by simp
      _ ≤ (J:ℝ)*d*N := by
        have hcard := card_le_card (erase_subset j (range J))
        rw [card_range] at hcard
        have hcardR : (((range J).erase j).card:ℝ)≤J := by exact_mod_cast hcard
        calc
          _ ≤ (J:ℝ)*(d*N) := mul_le_mul_of_nonneg_right hcardR (by positivity)
          _ = _ := by ring
    change ∑ k∈range J,f k ≤ _
    rw [← sum_erase_add _ _ hj,hdiag]
    linarith
  have hsq : ‖B‖^2≤(N:ℝ)*((J:ℝ)*N+(J:ℝ)^2*d*N) := by
    let g (m : ℕ) := ∑ j∈range J,u (m+2*j)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (fun m => ‖g m‖)
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hcs
    have hBnorm : ‖B‖≤∑ m∈range N,‖g m‖ := norm_sum_le _ _
    have hnon : 0≤∑ m∈range N,‖g m‖ := sum_nonneg fun _ _ => norm_nonneg _
    have hBsq : ‖B‖^2≤(∑ m∈range N,‖g m‖)^2 := by
      nlinarith [norm_nonneg B]
    have hsum : ∑ m∈range N,‖g m‖^2≤(J:ℝ)*N+(J:ℝ)^2*d*N := by
      simp only [g,norm_square_sum]
      rw [sum_comm]
      have hh : ∑ j∈range J, (∑ m∈range N,∑ k∈range J,
          (u (m+2*j)*conj (u (m+2*k))).re) ≤ ∑ _j∈range J,((N:ℝ)+J*d*N) :=
        sum_le_sum fun j hj => by rw [sum_comm]; exact hpair j hj
      refine hh.trans_eq ?_
      simp
      ring
    exact hBsq.trans (hcs.trans (mul_le_mul_of_nonneg_left hsum hNR.le))
  have hBnormsq : ‖B/((N:ℂ)*(J:ℂ))‖^2≤1/(J:ℝ)+d := by
    rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,div_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    refine hsq.trans_eq ?_
    field_simp
  have hBsmall : ‖B/((N:ℂ)*(J:ℂ))‖<e/2 := by
    dsimp [d] at hJinv hBnormsq
    nlinarith [norm_nonneg (B/((N:ℂ)*(J:ℂ)))]
  have herr : ‖S/(N:ℂ)-B/((N:ℂ)*(J:ℂ))‖<e/2 := by
    rw [show S/(N:ℂ)-B/((N:ℂ)*(J:ℂ))=((J:ℂ)*S-B)/((N:ℂ)*(J:ℂ)) by field_simp,
      norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,norm_sub_rev]
    apply (div_lt_iff₀ (by positivity)).mpr
    refine hdiff.trans_lt ?_
    have hn : (8*(J:ℝ)/e) < N := hK.trans_le (by exact_mod_cast (show K≤N by omega))
    have hh := (div_lt_iff₀ he).mp hn
    have hj := mul_lt_mul_of_pos_right hh hJR
    nlinarith
  rw [dist_zero_right]
  change ‖S/(N:ℂ)‖<e
  calc
    _ = ‖(S/(N:ℂ)-B/((N:ℂ)*(J:ℂ)))+B/((N:ℂ)*(J:ℂ))‖ := by rw [sub_add_cancel]
    _ ≤ ‖S/(N:ℂ)-B/((N:ℂ)*(J:ℂ))‖+‖B/((N:ℂ)*(J:ℂ))‖ := norm_add_le _ _
    _ < e := by linarith

lemma phase_corr (h r m : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ (m+2*r) : ℝ) : ℂ)) *
     conj (Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ)))).re =
      Real.cos (2 * Real.pi * (h:ℝ) * ((3^(2*r)-2^(2*r):ℕ):ℝ) / (2:ℝ)^(2*r) * (3/2:ℝ)^m) := by
  let t (m : ℕ) : ℝ := 2*Real.pi*(h:ℝ)*(3/2:ℝ)^m
  have he (m : ℕ) :
    2 * Real.pi * Complex.I * (h : ℂ) * (((3/2:ℝ)^m:ℝ):ℂ) = (t m:ℂ)*Complex.I := by
    dsimp [t]
    push_cast
    ring
  rw [he,he,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add]
  have hdiff : (t (m+2*r):ℂ)*Complex.I + (t m:ℂ)*(-Complex.I) =
      ((t (m+2*r)-t m:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [hdiff,Complex.exp_ofReal_mul_I_re]
  congr 1
  have hpow : (2:ℕ)^(2*r)≤3^(2*r) := Nat.pow_le_pow_left (by decide) _
  rw [Nat.cast_sub hpow]
  push_cast
  dsimp [t]
  rw [pow_add,div_pow (3:ℝ) 2 (2*r)]
  field_simp

lemma numerator5 (r : ℕ) : 5∣3^(2*r)-2^(2*r) := by
  have h : (2:ℕ)^2 ≡ (3:ℕ)^2 [MOD 5] := by decide
  have hp : (2:ℕ)^(2*r) ≡ (3:ℕ)^(2*r) [MOD 5] := by
    rw [pow_mul,pow_mul]
    exact h.pow r
  exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by decide) _)).mp hp

lemma numerator13 (r : ℕ) (hr : Even r) : 13∣3^(2*r)-2^(2*r) := by
  obtain ⟨k,rfl⟩ := hr
  have h : (2:ℕ)^4 ≡ (3:ℕ)^4 [MOD 13] := by decide
  have hp : (2:ℕ)^(4*k) ≡ (3:ℕ)^(4*k) [MOD 13] := by
    rw [pow_mul,pow_mul]
    exact h.pow k
  rw [show 2*(k+k)=4*k by ring]
  exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by decide) _)).mp hp

lemma parity_sum_bound (f : ℕ→ℝ) (d : ℝ)
    (he : ∀ᶠ N : ℕ in atTop, ∑ m∈range N,f (2*m) ≤ d*N)
    (ho : ∀ᶠ N : ℕ in atTop, ∑ m∈range N,f (2*m+1) ≤ d*N) :
    ∀ᶠ N : ℕ in atTop, ∑ m∈range N,f m ≤ d*N := by
  have hsplit (k : ℕ) : ∑ m∈range (2*k),f m =
      (∑ m∈range k,f (2*m)) + ∑ m∈range k,f (2*m+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1)=2*k+1+1 by omega]
      simp only [sum_range_succ,ih]
      ring
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  obtain ⟨K,hK⟩ := eventually_atTop.mp ho
  filter_upwards [eventually_ge_atTop (2*max M K)] with N hN
  obtain ⟨k,rfl|rfl⟩ := Nat.even_or_odd' N
  · have hkM : M≤k := by have := le_max_left M K; omega
    have hkK : K≤k := by have := le_max_right M K; omega
    rw [hsplit]
    push_cast
    linarith [hM k hkM,hK k hkK]
  · have hkM : M≤k+1 := by have := le_max_left M K; omega
    have hkK : K≤k := by have := le_max_right M K; omega
    rw [sum_range_succ,hsplit]
    have h := hM (k+1) hkM
    rw [sum_range_succ] at h
    push_cast at h ⊢
    linarith [hK k hkK]

/-- One-sided real correlation averages along the base-9/4 orbit starting at 1. -/
def H1 : Prop :=
  ∀ h r : ℕ, 0<h → ¬2∣h → ¬3∣h → 0<r →
    ∀ d : ℝ, 0<d → ∀ᶠ N : ℕ in atTop,
      ∑ m∈range N,Real.cos (2*Real.pi*(h:ℝ)*((3^(2*r)-2^(2*r):ℕ):ℝ) /
        (2:ℝ)^(2*r)*(9/4:ℝ)^m) ≤ d*N

/-- The corresponding base-9/4 orbit starting at 3/2. -/
def H2 : Prop :=
  ∀ h r : ℕ, 0<h → ¬2∣h → ¬3∣h → 0<r →
    ∀ d : ℝ, 0<d → ∀ᶠ N : ℕ in atTop,
      ∑ m∈range N,Real.cos (2*Real.pi*(h:ℝ)*((3^(2*r)-2^(2*r):ℕ):ℝ) /
        (2:ℝ)^(2*r)*((3/2:ℝ)*(9/4:ℝ)^m)) ≤ d*N

theorem main : H1 → H2 → OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1.H1 := by
  intro he ho h hh h2 h3
  let u (m : ℕ) := Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
      (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))
  change Tendsto (fun N : ℕ => (∑ m∈range N,u m)/(N:ℂ)) atTop (𝓝 0)
  apply one_sided_vdc u
  · intro m
    dsimp [u]
    have heq : 2 * Real.pi * Complex.I * (h:ℂ) * (((3/2:ℝ)^m:ℝ):ℂ) =
        ((2*Real.pi*(h:ℝ)*(3/2:ℝ)^m:ℝ):ℂ)*Complex.I := by push_cast; ring
    rw [heq,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im]
    simp
  · intro r hr d hd
    simp only [u,phase_corr]
    let f (m : ℕ) := Real.cos (2*Real.pi*(h:ℝ)*((3^(2*r)-2^(2*r):ℕ):ℝ) /
      (2:ℝ)^(2*r)*(3/2:ℝ)^m)
    change ∀ᶠ N : ℕ in atTop, ∑ m∈range N,f m ≤ d*N
    apply parity_sum_bound f d
    · have heq (m : ℕ) : (3/2:ℝ)^(2*m)=(9/4:ℝ)^m := by
        rw [pow_mul]
        norm_num
      simpa only [f,heq] using he h r hh h2 h3 hr d hd
    · have heq (m : ℕ) : (3/2:ℝ)^(2*m+1)=(3/2:ℝ)*(9/4:ℝ)^m := by
        rw [pow_succ',pow_mul]
        norm_num
      simpa only [f,heq] using ho h r hh h2 h3 hr d hd

end OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R3
