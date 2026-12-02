import OMAStatements.S_oeis_a076980

namespace OMA.R_oeis_a076980_R2

open OMA.S_oeis_a076980

/- Credit: @chenran818. The basic reduction, elementary small-base and prime-gap
   lemmas are adapted from R1, credited to @perturbedmuffin.
   This refinement removes all odd fixed bases by Matveev plus exact rational
   logarithm certificates, and confines crossing from below to logarithmic
   distance from the diagonal. -/

/- Explicit rational two-logarithm specialization of Matveev (2000),
   DOI: 10.1070/IM2000v064n06ABEH000314. Use t=2, D=1, A1=log x,
   A2=3, B=4*k in the bound for the nonzero expression x^y/10^k-1.
   The coefficient 1.4 * 30^5 * 2^4.5 * 3 is less than 3*10^9. -/
def H1 : Prop :=
  ∀ k x y : ℕ, 0 < k → 3 ≤ x → 0 < y → y ≤ 4*k → x^y ≠ 10^k →
    Real.exp (-(3000000000:ℝ)*Real.log x*(1+Real.log (4*(k:ℝ)))) <
      |(x:ℝ)^y/(10:ℝ)^k-1|

/- The remaining large-base crossing case has exponents within O(log k)
   of one another. Both monomials lie below 10^k. -/
def H2 : Prop :=
  ∀ k x y : ℕ, 11 ≤ k → 10 ≤ x → x ≤ y →
    max (x^y) (y^x) < 10^k → 10^k ≤ x^y+y^x →
    (y:ℝ)-(x:ℝ) < 6000000000*(1+Real.log (4*(k:ℝ))) →
    10^k+k^10 ≤ x^y+y^x

/- The unique pair of distinct Leyland values in one closed gap between consecutive primes. -/
def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → (∀ z, p < z → z < q → ¬ Nat.Prime z) →
    ∀ u v : ℕ, IsLeyland u → IsLeyland v → p ≤ u → u < v → v ≤ q → u = 54 ∧ v = 57

/- The corresponding shifted interval contains at most one Leyland value. -/
def H4 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → (∀ z, p < z → z < q → ¬ Nat.Prime z) →
    ∀ u v : ℕ, IsLeyland u → IsLeyland v → p + 2 ≤ u → u < v → v ≤ q + 1 → False


lemma tenth_power_le_ten_pow {n : ℕ} (hn : 10 ≤ n) : n^10 ≤ 10^n := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h := Nat.pow_le_pow_left (show 10*(n+1) ≤ 11*n by omega) 10
    rw [mul_pow, mul_pow] at h
    norm_num at h
    rw [pow_succ 10 n]
    omega

lemma leyland_digit_candidate {d : ℕ} (hd : 11 < d) :
    IsLeyland (10 ^ (d - 1) + (d - 1) ^ 10) ∧
      10 ^ (d - 1) ≤ 10 ^ (d - 1) + (d - 1) ^ 10 ∧
      10 ^ (d - 1) + (d - 1) ^ 10 < 10 ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [Nat.succ_sub_one]
  have hk : 11 ≤ k := by omega
  refine ⟨Or.inr ⟨10, k, by decide, by omega, rfl⟩, Nat.le_add_right _ _, ?_⟩
  rw [pow_succ 10 k]
  have := tenth_power_le_ten_pow (n := k) (by omega)
  have hpos : 0 < 10 ^ k := pow_pos (by decide) _
  omega

lemma leyland_min_le_candidate {d : ℕ} (hd : 11 < d) :
    sInf {m : ℕ | IsLeyland m ∧ 10 ^ (d - 1) ≤ m ∧ m < 10 ^ d} ≤
      10 ^ (d - 1) + (d - 1) ^ 10 :=
  Nat.sInf_le (leyland_digit_candidate hd)

lemma leyland_large_base_lower_ten {k x y : ℕ} (hx : 10 ≤ x) (hxy : x ≤ y)
    (hp : 10^k ≤ max (x^y) (y^x)) : 10^k + k^10 ≤ x^y + y^x := by
  have hy := hx.trans hxy
  have upper {a b : ℕ} (ha : 10 ≤ a) : (a^b)^10 ≤ 10^(a*b) := calc
    _ = (a^10)^b := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (10^a)^b := Nat.pow_le_pow_left (tenth_power_le_ten_pow ha) _
    _ = _ := (pow_mul ..).symm
  have lower {a b : ℕ} (ha : 10 ≤ a) (hb : 10 ≤ b) : (a*b)^10 ≤ 10^10*a^b := by
    have hb' : b^10 ≤ 10^10 * a^(b-10) := calc
      _ ≤ 10^b := tenth_power_le_ten_pow hb
      _ = 10^10 * 10^(b-10) := by rw [← pow_add, Nat.add_sub_of_le hb]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
    calc
      _ = a^10*b^10 := mul_pow _ _ _
      _ ≤ a^10*(10^10*a^(b-10)) := Nat.mul_le_mul_left _ hb'
      _ = 10^10*(a^10*a^(b-10)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hb]
  have hm : 10^(k*10) ≤ 10^(x*y) := by
    rw [pow_mul]
    rcases le_max_iff.mp hp with h | h
    · exact (Nat.pow_le_pow_left h 10).trans (upper hx)
    · exact (Nat.pow_le_pow_left h 10).trans (by simpa [Nat.mul_comm] using upper (b:=x) hy)
  have hk := Nat.pow_le_pow_left ((Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp hm) 10
  rw [mul_pow, Nat.mul_comm (k^10)] at hk
  have h0 : 0 < 10^10 := by decide
  have h1 := Nat.le_of_mul_le_mul_left (hk.trans (lower hx hy)) h0
  have h2 := Nat.le_of_mul_le_mul_left (hk.trans (by simpa [Nat.mul_comm] using lower hy hx)) h0
  omega

lemma leyland_binary_growth {k : ℕ} (hk : 64 ≤ k) : k ^ 10 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hp := Nat.pow_le_pow_left (show 15 * (n+1) ≤ 16 * n by omega) 10
    rw [mul_pow, mul_pow] at hp
    norm_num at hp
    rw [pow_succ 2 n]
    omega

lemma leyland_small_base_dominant {k x y : ℕ} (hk : 64 ≤ k)
    (hx : 2 ≤ x) (h10 : x ≤ 10) (h : 10 ^ k ≤ max (x ^ y) (y ^ x)) :
    k ≤ y ∧ 10 ^ k ≤ x ^ y := by
  have hy : 64 ≤ y := by
    by_contra! hy
    have A : x ^ y < 10 ^ k :=
      (Nat.pow_le_pow_left h10 y).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have B : y ^ x ≤ 64 ^ 10 :=
      (Nat.pow_le_pow_left (by omega : y ≤ 64) x).trans
        (Nat.pow_le_pow_right (by decide : 0 < 64) h10)
    have C : 64 ^ 10 < 10 ^ k :=
      (by decide : (64:ℕ) ^ 10 < 10 ^ 64).trans_le (Nat.pow_le_pow_right (by decide) hk)
    omega
  have hxy : y ^ x ≤ x ^ y :=
    (Nat.pow_le_pow_right (by omega : 0 < y) h10).trans
      ((leyland_binary_growth hy).trans (Nat.pow_le_pow_left hx _))
  rw [max_eq_left hxy] at h
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < (10:ℕ))).mp
    (h.trans (Nat.pow_le_pow_left h10 y)), h⟩

lemma leyland_common_power_gap {k x y g : ℕ} (hk : 64 ≤ k)
    (hky : k ≤ y) (hg : 2 ≤ g) (hgx : g ∣ x) (hg10 : g ∣ 10)
    (hs : 10 ^ k < x ^ y) : 10 ^ k + k ^ 10 ≤ x ^ y + y ^ x := by
  have hsub : g ^ k ∣ x ^ y - 10 ^ k :=
    Nat.dvd_sub (pow_dvd_pow_of_dvd_of_le hgx hky) (pow_dvd_pow_of_dvd hg10 k)
  have hsize := Nat.le_of_dvd (by omega : 0 < x ^ y - 10 ^ k) hsub
  have hh : k ^ 10 ≤ g ^ k := (leyland_binary_growth hk).trans (Nat.pow_le_pow_left hg k)
  omega

lemma leyland_small_shared_lower {k x y : ℕ} (hk : 64 ≤ k)
    (hx : x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 8)
    (h : 10 ^ k ≤ max (x ^ y) (y ^ x)) : 10 ^ k + k ^ 10 ≤ x ^ y + y ^ x := by
  obtain ⟨hky, hp⟩ := leyland_small_base_dominant hk (by omega : 2 ≤ x) (by omega : x ≤ 10) h
  have gap (g r : ℕ) (hg : 2 ≤ g) (hgx : g ∣ x) (hg10 : g ∣ 10)
      (hr : r.Prime) (hrx : ¬ r ∣ x) (hr10 : r ∣ 10) :
      10 ^ k + k ^ 10 ≤ x ^ y + y ^ x := by
    apply leyland_common_power_gap hk hky hg hgx hg10
    apply lt_of_le_of_ne hp
    intro heq
    have hdiv : r ∣ 10 ^ k := dvd_pow hr10 (by omega)
    rw [heq] at hdiv
    exact hrx (hr.dvd_of_dvd_pow hdiv)
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact gap 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact gap 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact gap 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact gap 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact gap 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma leyland_scaled_binary_growth {k : ℕ} (hk : 100 ≤ k) : (4*k) ^ 10 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hp := Nat.pow_le_pow_left (show 15 * (4 * (n+1)) ≤ 16 * (4*n) by omega) 10
    rw [mul_pow (15:ℕ), mul_pow (16:ℕ)] at hp
    norm_num only [Nat.reducePow] at hp
    rw [pow_succ 2 n]
    omega

lemma leyland_shared_large_lower {k x y : ℕ} (hk : 100 ≤ k)
    (hx : x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 8)
    (hs : 10 ^ k ≤ x ^ y + y ^ x) : 10 ^ k + k ^ 10 ≤ x ^ y + y ^ x := by
  apply leyland_small_shared_lower (by omega) hx
  by_contra! h
  have hlead : x^y < 10^k := lt_of_le_of_lt (le_max_left _ _) h
  have hx2 : 2 ≤ x := by omega
  have hx10 : x ≤ 10 := by omega
  have hy64 : 64 ≤ y := by
    by_contra! hy
    have ha : x ^ y ≤ 10 ^ 64 :=
      (Nat.pow_le_pow_left hx10 y).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hb : y ^ x ≤ 64 ^ 10 :=
      (Nat.pow_le_pow_left (by omega : y ≤ 64) x).trans (Nat.pow_le_pow_right (by decide) hx10)
    have hm : 10 ^ 64 + 64 ^ 10 < 10 ^ k :=
      (by decide : 10 ^ 64 + (64:ℕ) ^ 10 < 10^100).trans_le (Nat.pow_le_pow_right (by decide) hk)
    omega
  have hxy : y ^ x ≤ x ^ y :=
    (Nat.pow_le_pow_right (by omega : 0 < y) hx10).trans
      ((leyland_binary_growth hy64).trans (Nat.pow_le_pow_left hx2 _))
  have hky : k ≤ y := by
    by_contra! hh
    have hn : 10^(y+1) ≤ 10^k := Nat.pow_le_pow_right (by decide) hh
    rw [pow_succ] at hn
    have hbase := Nat.pow_le_pow_left hx10 y
    have hp : 0 < 10 ^ y := by positivity
    omega
  have h4 : y < 4*k := by
    have hl : (2:ℕ)^y < 2^(4*k) := calc
      2^y ≤ x^y := Nat.pow_le_pow_left hx2 y
      _ < 10^k := hlead
      _ ≤ 16^k := Nat.pow_le_pow_left (by decide) k
      _ = 2^(4*k) := (pow_mul 2 4 k).symm
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hl
  have hsmall : y^x < 2^k := calc
    y^x ≤ y^10 := Nat.pow_le_pow_right (by omega) hx10
    _ ≤ (4*k)^10 := Nat.pow_le_pow_left h4.le 10
    _ < 2^k := leyland_scaled_binary_growth hk
  obtain ⟨g, hg, hgx, hg10⟩ : ∃ g : ℕ, 2 ≤ g ∧ g ∣ x ∧ g ∣ 10 := by
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ⟨2, by decide, by decide, by decide⟩ | exact ⟨5, by decide, by decide, by decide⟩
  have hdv : g^k ∣ 10^k-x^y :=
    Nat.dvd_sub (pow_dvd_pow_of_dvd hg10 k) (pow_dvd_pow_of_dvd_of_le hgx hky)
  have hsize := Nat.le_of_dvd (by omega : 0 < 10^k-x^y) hdv
  have hcompare := Nat.pow_le_pow_left hg k
  omega

lemma leyland_small_full_sum_finite {x k y : ℕ}
    (hx : x ∈ ([2,3,4,5,6,7,8,9] : List ℕ)) (hk : 11 ≤ k) (hk' : k < 100)
    (h : 10^k ≤ x^y+y^x) : 10^k + k^10 ≤ x^y+y^x := by
  have cert : ∀ i : Fin 89, ∀ a ∈ ([2,3,4,5,6,7,8,9] : List ℕ),
      let n := i.val+11
      let m := Nat.log a (10^n-1)
      a^m+m^a < 10^n ∧
        10^n+n^10 ≤ a^(m+1)+(m+1)^a := by decide +kernel
  let m := Nat.log x (10^k-1)
  have hxi : 0 < x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  have hf := cert ⟨k-11, by omega⟩ x hx
  dsimp only at hf
  rw [show k-11+11 = k by omega] at hf
  change x^m+m^x < 10^k ∧ 10^k+k^10 ≤ x^(m+1)+(m+1)^x at hf
  have hmy : m+1 ≤ y := by
    by_contra hsmall
    have hym : y ≤ m := by omega
    have hsum := Nat.add_le_add (Nat.pow_le_pow_right hxi hym) (Nat.pow_le_pow_left hym x)
    exact (not_lt_of_ge (h.trans hsum)) hf.1
  exact hf.2.trans <| Nat.add_le_add (Nat.pow_le_pow_right hxi hmy)
    (Nat.pow_le_pow_left hmy x)

lemma leyland_common_exponent_gap {x y k : ℕ} (hk : 0 < k) (hc : ¬ y.Coprime k)
    (hne : 10^k ≠ x^y) : x^y + 2^k ≤ 10^k ∨ 10^k + 2^k ≤ x^y := by
  have hpos := Nat.gcd_pos_of_pos_right y hk
  change ¬ y.gcd k = 1 at hc
  obtain ⟨s, hs⟩ := Nat.gcd_dvd_left y k
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_right y k
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hj1 : 1 ≤ j := by omega
  rw [hj] at hs ht
  let A := 10^t
  let B := x^s
  have hA : 10^k = A^(j+1) := by rw [ht, Nat.mul_comm, pow_mul]
  have hB : x^y = B^(j+1) := by rw [hs, Nat.mul_comm, pow_mul]
  have hbase : 2^(j+1) ≤ 10^j := calc
    2^(j+1) ≤ 2^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4^j := by rw [pow_mul]; norm_num
    _ ≤ 10^j := Nat.pow_le_pow_left (by decide) j
  have hgap : 2^k ≤ A^j := calc
    2^k = (2^(j+1))^t := by rw [ht, pow_mul]
    _ ≤ (10^j)^t := Nat.pow_le_pow_left hbase t
    _ = A^j := by dsimp [A]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hA, hB] at hne ⊢
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hlt : A < B := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) hab
    right
    calc
      A^(j+1) + 2^k ≤ A^j * (A+1) := by rw [pow_succ, Nat.mul_add, mul_one]; omega
      _ ≤ B^j * B := Nat.mul_le_mul (Nat.pow_le_pow_left hlt.le _) hlt
      _ = B^(j+1) := (pow_succ _ _).symm
  · have hlt : B < A := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) hba
    left
    calc
      B^(j+1) + 2^k ≤ A^j * B + A^j :=
        Nat.add_le_add (by simpa only [pow_succ] using Nat.mul_le_mul_right B (Nat.pow_le_pow_left hlt.le j)) hgap
      _ = A^j * (B+1) := (Nat.mul_succ _ _).symm
      _ ≤ A^(j+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hlt


lemma leyland_small_odd_exponent_lower {x y k : ℕ} (hk : 100 ≤ k)
    (hx : x = 3 ∨ x = 7 ∨ x = 9) (hc : ¬y.Coprime k)
    (hs : 10^k ≤ x^y + y^x) : 10^k + k^10 ≤ x^y + y^x := by
  have hx2 : 2 ≤ x := by omega
  have hx10 : x ≤ 10 := by omega
  have hy : 0 < y := by
    by_contra! hz
    have hy0 : y = 0 := by omega
    rw [hy0, pow_zero, zero_pow (by omega : x ≠ 0)] at hs
    have ht : 10 ≤ 10^k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ k by omega)
    omega
  have hne : 10^k ≠ x^y := by
    intro he
    have hdiv : 2 ∣ 10^k := dvd_pow (by decide) (by omega)
    rw [he] at hdiv
    have hxdiv := Nat.prime_two.dvd_of_dvd_pow hdiv
    omega
  rcases leyland_common_exponent_gap (by omega : 0 < k) hc hne with hlo | hhi
  · have hlead : x^y < 10^k := by
      have hp : 0 < 2^k := by positivity
      omega
    have hy4 : y < 4*k := by
      have hl : (2:ℕ)^y < 2^(4*k) := calc
        2^y ≤ x^y := Nat.pow_le_pow_left hx2 y
        _ < 10^k := hlead
        _ ≤ 16^k := Nat.pow_le_pow_left (by decide) k
        _ = 2^(4*k) := (pow_mul 2 4 k).symm
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hl
    have hsmall : y^x < 2^k :=
      ((Nat.pow_le_pow_right hy hx10).trans (Nat.pow_le_pow_left hy4.le 10)).trans_lt
        (leyland_scaled_binary_growth hk)
    omega
  · have hp := leyland_binary_growth (by omega : 64 ≤ k)
    omega


theorem leyland_small {m : ℕ} (hm : m ≤ 57) :
    IsLeyland m ↔ m = 3 ∨ m = 8 ∨ m = 17 ∨ m = 32 ∨ m = 54 ∨ m = 57 := by
  constructor
  · rintro (h | ⟨x,y,hx,hy,he⟩)
    · exact Or.inl h
    have bound (u v : ℕ) (h : 1 < v) (huv : v ^ u ≤ 57) : u ≤ 5 := by
      by_contra! hu
      have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ u by omega)
      have h2 := Nat.pow_le_pow_left (show 2 ≤ v by omega) u
      norm_num at h1
      omega
    have bx := bound x y hy (by omega)
    have by' := bound y x hx (by omega)
    interval_cases x <;> interval_cases y <;> norm_num at he <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨2, 2, by decide, by decide, rfl⟩
    · exact Or.inr ⟨2, 3, by decide, by decide, rfl⟩
    · exact Or.inr ⟨2, 4, by decide, by decide, rfl⟩
    · exact Or.inr ⟨3, 3, by decide, by decide, rfl⟩
    · exact Or.inr ⟨2, 5, by decide, by decide, rfl⟩

theorem leyland_fifth_sixth : a 5 = 54 ∧ a 6 = 57 := by
  classical
  have filter_eq (d : ℕ) (hd : d ≤ 57) : (Finset.range d).filter IsLeyland =
      (Finset.range d).filter (fun m ↦ m=3 ∨ m=8 ∨ m=17 ∨ m=32 ∨ m=54 ∨ m=57) := by
    apply Finset.filter_congr
    intro m hm
    exact leyland_small ((Finset.mem_range.mp hm).le.trans hd)
  have h54 : Nat.count IsLeyland 54 = 4 := by
    rw [Nat.count_eq_card_filter_range, filter_eq 54 (by decide)]
    decide
  have h57 : Nat.count IsLeyland 57 = 5 := by
    rw [Nat.count_eq_card_filter_range, filter_eq 57 (by decide)]
    decide
  constructor
  · change Nat.nth IsLeyland 4 = 54
    rw [← h54]
    exact Nat.nth_count ((leyland_small (by decide : 54 ≤ 57)).mpr (by decide))
  · change Nat.nth IsLeyland 5 = 57
    rw [← h57]
    exact Nat.nth_count ((leyland_small (by decide : 57 ≤ 57)).mpr (by decide))

lemma prime_gap_at (u : ℕ) (hu : 2 ≤ u) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ u ∧ u < q ∧
      ∀ z : ℕ, p < z → z < q → ¬ z.Prime := by
  have hex : ∃ q : ℕ, u < q ∧ q.Prime := Nat.exists_infinite_primes (u + 1)
  refine ⟨Nat.findGreatest Nat.Prime u, Nat.find hex,
    Nat.findGreatest_spec hu Nat.prime_two, (Nat.find_spec hex).2,
    Nat.findGreatest_le _, (Nat.find_spec hex).1, ?_⟩
  intro z hpz hzq hz
  by_cases hzu : z ≤ u
  · exact (Nat.findGreatest_is_greatest hpz hzu) hz
  · exact (Nat.find_min hex hzq) ⟨by omega, hz⟩

lemma leyland_infinite : (Set.ofPred IsLeyland).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  refine ⟨2 ^ (b+2) + (b+2) ^ 2, Or.inr ⟨2, b+2, by decide, by omega, rfl⟩, ?_⟩
  have h := Nat.lt_two_pow_self (n := b+2)
  omega

lemma consecutive_info {n : ℕ} (hn : 0 < n) :
    IsLeyland (a n) ∧ IsLeyland (a (n+1)) ∧ a n < a (n+1) ∧ 3 ≤ a n := by
  have hu := Nat.nth_mem_of_infinite leyland_infinite (n-1)
  have hv := Nat.nth_mem_of_infinite leyland_infinite (n+1-1)
  refine ⟨hu, hv, Nat.nth_strictMono leyland_infinite (by omega), ?_⟩
  by_contra! hsmall
  have h := (leyland_small (m := a n) (by omega)).mp hu
  omega

open Finset

lemma log_interval (z lo hi : ℚ) (hz0:0≤z) (hz1:z<1) (n:ℕ)
    (hl:lo≤2*(∑ i∈range n, z^(2*i+1)/(2*i+1)))
    (hh:2*((∑ i∈range n, z^(2*i+1)/(2*i+1))+z^(2*n+1)/(1-z^2))≤hi) :
    (lo:ℝ) ≤ Real.log ((1+(z:ℝ))/(1-(z:ℝ))) ∧
    Real.log ((1+(z:ℝ))/(1-(z:ℝ))) ≤ (hi:ℝ) := by
  have h0:0≤(z:ℝ) := by exact_mod_cast hz0
  have h1:(z:ℝ)<1 := by exact_mod_cast hz1
  have hL:=Real.sum_range_le_log_div h0 h1 n
  have hU:=Real.log_div_le_sum_range_add h0 h1 n
  have hcL : (lo:ℝ) ≤ 2*(∑ i∈range n, (z:ℝ)^(2*i+1)/(2*i+1)) := by exact_mod_cast hl
  have hcU : 2*((∑ i∈range n, (z:ℝ)^(2*i+1)/(2*i+1))+(z:ℝ)^(2*n+1)/(1-(z:ℝ)^2)) ≤ (hi:ℝ) := by exact_mod_cast hh
  constructor <;> linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma log3 : (10986122886681096913952452369225257046474:ℝ)/10^40 ≤ Real.log 3 ∧ Real.log 3 ≤ (10986122886681096913952452369225257046475:ℝ)/10^40 := by
  have h:=log_interval (1/2) (10986122886681096913952452369225257046474/10^40) (10986122886681096913952452369225257046475/10^40) (by norm_num) (by norm_num) 72 (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma log7 : (19459101490553133051053527434431797296370:ℝ)/10^40 ≤ Real.log 7 ∧ Real.log 7 ≤ (19459101490553133051053527434431797296371:ℝ)/10^40 := by
  have h:=log_interval (3/4) (19459101490553133051053527434431797296370/10^40) (19459101490553133051053527434431797296371/10^40) (by norm_num) (by norm_num) 175 (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma log9 : (21972245773362193827904904738450514092949:ℝ)/10^40 ≤ Real.log 9 ∧ Real.log 9 ≤ (21972245773362193827904904738450514092950:ℝ)/10^40 := by
  have h:=log_interval (4/5) (21972245773362193827904904738450514092949/10^40) (21972245773362193827904904738450514092950/10^40) (by norm_num) (by norm_num) 226 (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma log10 : (23025850929940456840179914546843642076011:ℝ)/10^40 ≤ Real.log 10 ∧ Real.log 10 ≤ (23025850929940456840179914546843642076012:ℝ)/10^40 := by
  have h:=log_interval (9/11) (23025850929940456840179914546843642076011/10^40) (23025850929940456840179914546843642076012/10^40) (by norm_num) (by norm_num) 251 (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h


lemma log10_pos : (2:ℝ) < Real.log 10 := by
  have h:=log10.1
  norm_num at h ⊢
  linarith

lemma log10_upper : Real.log 10 < 3 := by
  have h:=log10.2
  norm_num at h ⊢
  linarith

lemma det_exclude (p q x y k:ℕ)
    (hcop:q.Coprime p) (hy:0<y) (hyq:y<q) (hq:q≤500000000000000)
    (hymax:y≤40000000000000)
    (happrox: |(q:ℝ)*Real.log x-(p:ℝ)*Real.log 10|≤1/40000000000000)
    (hlog: |(y:ℝ)*Real.log x-(k:ℝ)*Real.log 10| < 1/10^50) : False := by
  have hne : y*p ≠ k*q := by
    intro he
    have hd : q ∣ y*p := by rw [he];exact dvd_mul_left q k
    have hd' := hcop.dvd_of_dvd_mul_right hd
    exact (not_le_of_gt hyq) (Nat.le_of_dvd hy hd')
  have hdet : 1 ≤ |(y:ℝ)*(p:ℝ)-(k:ℝ)*(q:ℝ)| := by
    rw [le_abs]
    rcases lt_or_gt_of_ne hne with hl|hl
    · right
      have h : y*p+1≤k*q := by omega
      have hh : (y:ℝ)*p+1≤(k:ℝ)*q := by exact_mod_cast h
      linarith
    · left
      have h : k*q+1≤y*p := by omega
      have hh : (k:ℝ)*q+1≤(y:ℝ)*p := by exact_mod_cast h
      linarith
  have hq' : (q:ℝ)≤500000000000000 := by exact_mod_cast hq
  have hy' : (y:ℝ)≤40000000000000 := by exact_mod_cast hymax
  have h1 : |(q:ℝ)*((y:ℝ)*Real.log x-(k:ℝ)*Real.log 10)| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(q:ℝ))]
    calc
      _ ≤ (q:ℝ)*(1/10^50) := mul_le_mul_of_nonneg_left hlog.le (by positivity)
      _ ≤ (500000000000000:ℝ)*(1/10^50) := mul_le_mul_of_nonneg_right hq' (by positivity)
      _ ≤ _ := by norm_num
  have h2 : |(y:ℝ)*((q:ℝ)*Real.log x-(p:ℝ)*Real.log 10)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(y:ℝ))]
    calc
      _ ≤ (y:ℝ)*(1/40000000000000) := mul_le_mul_of_nonneg_left happrox (by positivity)
      _ ≤ _ := by linarith
  have hh : |((y:ℝ)*(p:ℝ)-(k:ℝ)*(q:ℝ))*Real.log 10| ≤ 3/2 := by
    rw [show ((y:ℝ)*(p:ℝ)-(k:ℝ)*(q:ℝ))*Real.log 10 =
      (q:ℝ)*((y:ℝ)*Real.log x-(k:ℝ)*Real.log 10) -
      (y:ℝ)*((q:ℝ)*Real.log x-(p:ℝ)*Real.log 10) by ring]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul,abs_of_pos (by linarith [log10_pos] : 0<Real.log 10)] at hh
  nlinarith [log10_pos]

lemma bounded_discrepancy (x y k:ℕ) (hx:x=3∨x=7∨x=9)
    (hy:0<y) (hymax:y≤40000000000000) :
    ¬ |(y:ℝ)*Real.log x-(k:ℝ)*Real.log 10| < 1/10^50 := by
  intro h
  rcases hx with rfl|rfl|rfl
  · apply det_exclude 50254680409681 105328949219017 3 y k
      (by decide) hy (by omega) (by decide) hymax ?_ h
    norm_num
    rw [abs_le]
    constructor <;> linarith [log3.1,log3.2,log10.1,log10.2]
  · apply det_exclude 401505470125850 475099279746379 7 y k
      (by decide) hy (by omega) (by decide) hymax ?_ h
    norm_num
    rw [abs_le]
    constructor <;> linarith [log7.1,log7.2,log10.1,log10.2]
  · apply det_exclude 120743489828123 126533337839945 9 y k
      (by decide) hy (by omega) (by decide) hymax ?_ h
    norm_num
    rw [abs_le]
    constructor <;> linarith [log9.1,log9.2,log10.1,log10.2]



lemma counterexample_bounds {x y k:ℕ} (hk:100≤k) (hx:x=3∨x=7∨x=9) (hxy:x≤y)
    (hl:10^k≤x^y+y^x) (hu:x^y+y^x<10^k+k^10) :
    0<y ∧ y<4*k ∧
    |(x:ℝ)^y/10^k-1|≤((4*(k:ℝ))^10)/10^k := by
  have hx3:3≤x := by omega
  have hx10:x≤10 := by omega
  have hypos:0<y := by omega
  have h10:=tenth_power_le_ten_pow (n:=k) (by omega)
  have hpow : 2*10^k≤(81:ℕ)^k := calc
    _ ≤ 2^k*10^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : 1≤k))
    _ = 20^k := by rw [←mul_pow];rfl
    _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  have hy : y<4*k := by
    by_contra! h
    have hP : 81^k ≤ x^y := calc
      _ = 3^(4*k) := by rw [pow_mul];rfl
      _ ≤ 3^y := Nat.pow_le_pow_right (by decide) h
      _ ≤ _ := Nat.pow_le_pow_left hx3 _
    omega
  have hY : y^x≤(4*k)^10 :=
    (Nat.pow_le_pow_left hy.le x).trans (Nat.pow_le_pow_right (by omega) hx10)
  have hK : k^10≤(4*k)^10 := Nat.pow_le_pow_left (by omega) _
  refine ⟨hypos,hy,?_⟩
  have hcL : (10:ℝ)^k ≤ (x:ℝ)^y+(y:ℝ)^x := by exact_mod_cast hl
  have hcU : (x:ℝ)^y+(y:ℝ)^x < (10:ℝ)^k+(k:ℝ)^10 := by exact_mod_cast hu
  have hcY : (y:ℝ)^x≤(4*(k:ℝ))^10 := by exact_mod_cast hY
  have hcK : (k:ℝ)^10≤(4*(k:ℝ))^10 := by exact_mod_cast hK
  have hp : 0<(10:ℝ)^k := by positivity
  rw [abs_le]
  constructor
  · have hb : -(4*(k:ℝ))^10 ≤ (x:ℝ)^y-(10:ℝ)^k := by linarith
    have hh:=div_le_div_of_nonneg_right hb hp.le
    rw [neg_div,sub_div,div_self (ne_of_gt hp)] at hh
    exact hh
  · have hb : (x:ℝ)^y-(10:ℝ)^k ≤ (4*(k:ℝ))^10 := by
      linarith [show 0≤(y:ℝ)^x by positivity]
    have hh:=div_le_div_of_nonneg_right hb hp.le
    rw [sub_div,div_self (ne_of_gt hp)] at hh
    exact hh

lemma small_ratio_bound {k:ℕ} (hk:100≤k) : (4*(k:ℝ))^10/(10:ℝ)^k < 1/10^60 := by
  have h : (4*(k:ℝ))^10 < (2:ℝ)^k := by exact_mod_cast leyland_scaled_binary_growth hk
  calc
    _ < (2:ℝ)^k/(10:ℝ)^k := div_lt_div_of_pos_right h (by positivity)
    _ = (1/5:ℝ)^k := by rw [←div_pow];norm_num
    _ ≤ (1/5:ℝ)^100 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ < _ := by norm_num

lemma small_log_bound {r:ℝ} (hr:0<r) (h:|r-1|<1/10^60) : |Real.log r|<1/10^50 := by
  have hh:=abs_lt.mp h
  have hhalf : 1/2≤r := by norm_num at hh ⊢;linarith
  have h1:=Real.log_le_sub_one_of_pos hr
  have h2:=Real.one_sub_inv_le_log_of_pos hr
  have hlow : (1-r)/r < 2/10^60 := by
    apply (div_lt_iff₀ hr).mpr
    have hm : (2/10^60:ℝ)*(1/2) ≤ (2/10^60)*r :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)
    linarith
  have he : 1-r⁻¹= -((1-r)/r) := by field_simp;ring
  rw [he] at h2
  rw [abs_lt]
  constructor <;> linarith

lemma bounded_small_bases {x y k:ℕ} (hk:100≤k) (hk':k≤10000000000000)
    (hx:x=3∨x=7∨x=9) (hxy:x≤y)
    (hl:10^k≤x^y+y^x) : 10^k+k^10≤x^y+y^x := by
  by_contra! hu
  obtain ⟨hy,hy4,hb⟩:=counterexample_bounds hk hx hxy hl hu
  have hh:=small_log_bound (r:=(x:ℝ)^y/10^k) (by
    have hxpos:0<x := by omega
    positivity) (hb.trans_lt (small_ratio_bound hk))
  have hxpos:0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hh
  exact bounded_discrepancy x y k hx hy (by omega) hh

lemma log_linear_bound {k:ℕ} (hk:10000000000000≤k) :
    Real.log (4*(k:ℝ)) ≤ 42+(k:ℝ)/10000000000000 := by
  have hkp:0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have h4:Real.log 4 < 3 :=
    (Real.log_le_log (by norm_num) (by norm_num : (4:ℝ)≤10)).trans_lt log10_upper
  have h:=Real.log_le_sub_one_of_pos (x:=(k:ℝ)/10000000000000) (by positivity)
  have hEq : Real.log (4*(k:ℝ)) =
      Real.log 4+Real.log ((k:ℝ)/10000000000000)+13*Real.log 10 := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_div (by positivity) (by norm_num)]
    rw [show (10000000000000:ℝ)=10^13 by norm_num,Real.log_pow]
    push_cast
    ring
  rw [hEq]
  linarith [log10_upper]

lemma large_ratio_bound {k:ℕ} (hk:10000000000000≤k) :
    (4*(k:ℝ))^10/10^k < Real.exp (-(10000000000:ℝ)*(1+Real.log (4*(k:ℝ)))) := by
  have hkp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hp : 0<(4*(k:ℝ))^10/10^k := by positivity
  apply (Real.log_lt_log_iff hp (Real.exp_pos _)).mp
  rw [Real.log_exp,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have hL := log_linear_bound hk
  have hkR : (10000000000000:ℝ)≤k := by exact_mod_cast hk
  have hK : 2*(k:ℝ) ≤ (k:ℝ)*Real.log 10 := by
    nlinarith [mul_le_mul_of_nonneg_left log10_pos.le hkp.le]
  push_cast
  have hL2 : Real.log (4*(k:ℝ)) ≤ (k:ℝ)/100000000000 := by
    linarith only [hL,hkR]
  have hL3 : (10000000010:ℝ)*Real.log (4*(k:ℝ)) ≤ (k:ℝ)/5 := by
    calc
      _ ≤ (10000000010:ℝ)*((k:ℝ)/100000000000) := mul_le_mul_of_nonneg_left hL2 (by norm_num)
      _ ≤ _ := by linarith only [hkp]
  linarith only [hL3,hK,hkR]

lemma small_bases_all
    (hmat:∀ k x y:ℕ,10000000000000≤k → 0<y → y≤4*k → (x=3∨x=7∨x=9) →
      Real.exp (-(10000000000:ℝ)*(1+Real.log (4*(k:ℝ)))) <
        |(x:ℝ)^y/(10:ℝ)^k-1|)
    {x y k:ℕ} (hk:100≤k) (hx:x=3∨x=7∨x=9) (hxy:x≤y)
    (hl:10^k≤x^y+y^x) : 10^k+k^10≤x^y+y^x := by
  by_cases h:k≤10000000000000
  · exact bounded_small_bases hk h hx hxy hl
  · by_contra! hu
    obtain ⟨hy,hy4,hb⟩:=counterexample_bounds hk hx hxy hl hu
    have hm:=hmat k x y (by omega) hy hy4.le hx
    exact (not_lt_of_ge (hb.trans (large_ratio_bound (by omega : 10000000000000≤k)).le)) hm


lemma matveev_small
    (hmat : ∀ k x y:ℕ, 0<k → 3≤x → 0<y → y≤4*k → x^y≠10^k →
      Real.exp (-(3000000000:ℝ)*Real.log x*(1+Real.log (4*(k:ℝ)))) <
        |(x:ℝ)^y/(10:ℝ)^k-1|) :
    ∀ k x y:ℕ,10000000000000≤k → 0<y → y≤4*k → (x=3∨x=7∨x=9) →
      Real.exp (-(10000000000:ℝ)*(1+Real.log (4*(k:ℝ)))) <
        |(x:ℝ)^y/(10:ℝ)^k-1| := by
  intro k x y hk hy hyk hx
  have hx3:3≤x := by omega
  have hne : x^y≠10^k := by
    intro he
    have heven:2∣(10:ℕ)^k := dvd_pow (by decide) (by omega)
    rw [←he] at heven
    have hdiv:=Nat.prime_two.dvd_of_dvd_pow heven
    rcases hx with rfl|rfl|rfl <;> norm_num at hdiv
  have h:=hmat k x y (by omega) hx3 hy hyk hne
  have hxpos:0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have hlog : Real.log x < 3 := (Real.log_le_log hxpos (by exact_mod_cast (show x≤10 by omega))).trans_lt log10_upper
  have hk4:1≤4*(k:ℝ) := by
    have : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
    linarith
  have hnon := Real.log_nonneg hk4
  apply lt_of_le_of_lt ?_ h
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

lemma near_diagonal
    (hmat : ∀ k x y:ℕ, 0<k → 3≤x → 0<y → y≤4*k → x^y≠10^k →
      Real.exp (-(3000000000:ℝ)*Real.log x*(1+Real.log (4*(k:ℝ)))) <
        |(x:ℝ)^y/(10:ℝ)^k-1|)
    {k x y:ℕ} (hk:11≤k) (hx:10≤x) (hxy:x≤y)
    (hmax:max (x^y) (y^x)<10^k)
    (hsum:10^k≤x^y+y^x) :
    (y:ℝ)-(x:ℝ)<6000000000*(1+Real.log (4*(k:ℝ))) := by
  have hxylt : x^y<10^k := lt_of_le_of_lt (le_max_left _ _) hmax
  have hylt : y<k := (Nat.pow_lt_pow_iff_right (by decide:1<(10:ℕ))).mp
    ((Nat.pow_le_pow_left hx y).trans_lt hxylt)
  have hmp := hmat k x y (by omega) (by omega) (by omega) (by omega) hxylt.ne
  have hxR:(10:ℝ)≤x := by exact_mod_cast hx
  have hxp:0<(x:ℝ) := by linarith
  have hyp:0<(y:ℝ) := by exact_mod_cast (show 0<y by omega)
  have hkR:(1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
  have hlx : 2<Real.log x := log10_pos.trans_le (Real.log_le_log (by norm_num) hxR)
  have hL : 0≤1+Real.log (4*(k:ℝ)) :=
    add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hc1 : (x:ℝ)^y<(10:ℝ)^k := by exact_mod_cast hxylt
  have hc2 : (10:ℝ)^k≤(x:ℝ)^y+(y:ℝ)^x := by exact_mod_cast hsum
  have ht : (x:ℝ)^y/(10:ℝ)^k<1 := (div_lt_one (by positivity)).mpr hc1
  have hrat : |(x:ℝ)^y/(10:ℝ)^k-1| ≤ (y:ℝ)^x/(x:ℝ)^y := by
    rw [abs_of_neg (sub_neg.mpr ht)]
    calc
      _ ≤ (y:ℝ)^x/(10:ℝ)^k := by
        have hd : 0<(10:ℝ)^k := by positivity
        have heq : -((x:ℝ)^y/(10:ℝ)^k-1)=((10:ℝ)^k-(x:ℝ)^y)/(10:ℝ)^k := by field_simp;ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith) hd.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hc1.le
  have hlog := Real.log_le_sub_one_of_pos (x:=(y:ℝ)/(x:ℝ)) (by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hxp.le
  have hlog' : (x:ℝ)*(Real.log y-Real.log x) ≤ (y:ℝ)-(x:ℝ) := by
    calc
      _ ≤ (x:ℝ)*((y:ℝ)/(x:ℝ)-1) := hmul
      _ = _ := by field_simp <;> ring
  have he : (x:ℝ)*Real.log y-(y:ℝ)*Real.log x ≤
      -((y:ℝ)-(x:ℝ))*(Real.log x-1) := by linarith
  have hratlog : (y:ℝ)^x/(x:ℝ)^y ≤
      Real.exp (-((y:ℝ)-(x:ℝ))*(Real.log x-1)) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp]
    exact he
  by_contra! hbad
  have hpow := mul_le_mul_of_nonneg_right hbad (show 0≤Real.log x-1 by linarith)
  have hmul2 := mul_le_mul_of_nonneg_left (show Real.log x≤2*(Real.log x-1) by linarith)
      (show 0≤3000000000*(1+Real.log (4*(k:ℝ))) by positivity)
  have hexp : Real.exp (-((y:ℝ)-(x:ℝ))*(Real.log x-1)) ≤
      Real.exp (-(3000000000:ℝ)*Real.log x*(1+Real.log (4*(k:ℝ)))) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hpow,hmul2]
  exact (not_lt_of_ge (hrat.trans (hratlog.trans hexp))) hmp


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a076980.main := by
  intro hmat hcross hgap hshift
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    let k := d - 1
    have hk : 11 ≤ k := by dsimp [k]; omega
    refine le_antisymm (leyland_min_le_candidate hd) ?_
    refine le_csInf (s := {m : ℕ | IsLeyland m ∧ 10 ^ (d-1) ≤ m ∧ m < 10 ^ d})
      ⟨_, leyland_digit_candidate hd⟩ ?_
    rintro m ⟨hley, hlo, _⟩
    change 10 ^ k ≤ m at hlo
    change 10 ^ k + k ^ 10 ≤ m
    have hsorted (x y : ℕ) (hx : 1 < x) (hxy : x ≤ y) (hl : 10 ^ k ≤ x ^ y + y ^ x) :
        10 ^ k + k ^ 10 ≤ x ^ y + y ^ x := by
      by_cases hbig : 10 ≤ x
      · by_cases hp : 10 ^ k ≤ max (x ^ y) (y ^ x)
        · exact leyland_large_base_lower_ten hbig hxy hp
        · exact hcross k x y hk hbig hxy (by omega) hl (near_diagonal hmat hk hbig hxy (by omega) hl)
      by_cases hcut : k < 100
      · apply leyland_small_full_sum_finite (y := y) _ hk hcut hl
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      by_cases hshared : x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 8
      · exact leyland_shared_large_lower (by omega) hshared hl
      have hodd : x = 3 ∨ x = 7 ∨ x = 9 := by omega
      exact small_bases_all (matveev_small hmat) (by omega) hodd hxy hl
    rcases hley with rfl | ⟨x, y, hx, hy, rfl⟩
    · have ht : 10 ^ 1 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at ht
      omega
    · rcases le_total x y with h | h
      · exact hsorted x y hx h hlo
      · simpa only [Nat.add_comm (y ^ x) (x ^ y)] using
          (hsorted y x hy h (by simpa only [Nat.add_comm (y ^ x) (x ^ y)] using hlo))
  · intro n hn
    obtain ⟨hu, hv, hlt, hmin⟩ := consecutive_info hn
    by_cases h3 : a n = 3
    · exact ⟨2, by decide, by omega, by omega⟩
    obtain ⟨p, q, hp, hq, hpu, huq, hfree⟩ := prime_gap_at (a n - 2) (by omega)
    refine ⟨q, hq, by omega, ?_⟩
    by_contra! hbad
    exact hshift p q hp hq (by omega) hfree _ _ hu hv (by omega) hlt (by omega)
  · intro n hn hn5
    obtain ⟨hu, hv, hlt, hmin⟩ := consecutive_info hn
    obtain ⟨p, q, hp, hq, hpu, huq, hfree⟩ := prime_gap_at (a n) (by omega)
    refine ⟨q, hq, huq, ?_⟩
    by_contra! hbad
    have he := (hgap p q hp hq (by omega) hfree _ _ hu hv hpu hlt hbad).1
    have heq : a n = a 5 := he.trans leyland_fifth_sixth.1.symm
    have hind := (Nat.nth_strictMono leyland_infinite).injective heq
    omega

end OMA.R_oeis_a076980_R2
