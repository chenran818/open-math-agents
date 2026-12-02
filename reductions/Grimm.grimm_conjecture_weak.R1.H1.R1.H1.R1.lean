import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1
import Mathlib

-- Reduction Grimm.grimm_conjecture_weak.R1.H1.R1.H1.R1 of step Grimm.grimm_conjecture_weak.R1.H1.R1.H1
-- Credit: @chenran818

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R1

/-! The explicit Matveev theorem gives a finite range, but its constants do not justify the parent's k=2^38 cutoff by themselves. H1 below is a very conservative integer form of the real degree-one, three-logarithm estimate: Matveev, Izv. Math. 64(6) (2000), Corollary 2.3, or Bugeaud–Mignotte–Siksek, Annals 163 (2006), theorem 9.4, https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf. Take the rational numbers p1,p2,B1/B2 and coefficients e1,-e2,1 (or reverse them if the other denominator is larger). A1=A2=s, A3=b bound the modified logarithmic heights; 1+log max e ≤2t. The real constant 1.4*30^6*3^4.5 < 2*10^11; log 2 > 1/2, so the integer exponent 10^15*s²*b*t is more than sufficient. Only its formalization is missing. H2 is the remaining explicitly bounded, but computationally enormous, finite search. Credit @jfpvazquez95 for the parent prime-counting and cofactor reduction. -/

private lemma cofactor_bits {k q B : ℕ} (hk : 0 < k) (hB : 0<B) (hq : 0 < q)
    (hcount : k ≤ 5*(Nat.log 2 k+1)*q)
    (hfactor : B^q ≤ (k-1).factorial) :
    Nat.log 2 B+1 ≤ 6*(Nat.log 2 k+1)^2 := by
  let m := Nat.log 2 k+1
  have h1 : 2^(Nat.log 2 B*q) ≤ B^q := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hB.ne') _
  have hfact : (k-1).factorial ≤ k^k := by
    calc
      _ ≤ (k-1)^(k-1) := Nat.factorial_le_pow _
      _ ≤ k^(k-1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ k^k := Nat.pow_le_pow_right hk (by omega)
  have hkpow : k^k ≤ 2^(m*k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) k).le _
  have hall : 2^(Nat.log 2 B*q) ≤ 2^(m*k) := h1.trans (hfactor.trans (hfact.trans hkpow))
  have hmul := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hall
  have hc : m*k ≤ (5*m^2)*q := by
    calc
      _ ≤ m*(5*m*q) := Nat.mul_le_mul_left _ hcount
      _ = _ := by ring
  have hb : Nat.log 2 B ≤ 5*m^2 := Nat.le_of_mul_le_mul_right (hmul.trans hc) hq
  change Nat.log 2 B+1 ≤ 6*m^2
  have hm : 0 < m := by dsimp [m]; omega
  nlinarith

private lemma exponent_bound {n k p e B : ℕ} (hn : 0 < n) (hk : k < n)
    (hp : 2≤ p) (hB : 1≤B) (hnear : p^e*B < n+k) :
    e ≤ Nat.log 2 n+1 := by
  have hpow : 2^e ≤ p^e*B := by
    calc
      _ ≤ p^e := Nat.pow_le_pow_left hp _
      _ ≤ p^e*B := by
        simpa using Nat.mul_le_mul_left (p^e) hB
  have hn' : n<2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  have ht : 2*n < 2^(Nat.log 2 n+2) := by
    rw [show Nat.log 2 n+2=Nat.log 2 n+1+1 by omega,pow_succ]
    omega
  have hlt : 2^e < 2^(Nat.log 2 n+2) := hpow.trans_lt (hnear.trans (by omega))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hlt
  omega

private lemma polynomial_tail (l : ℕ) (hl : 128≤ l) : (10^19:ℕ)*(l+2)^5 ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have hstep : (l+3)^5 ≤ 2*(l+2)^5 := by
      have h10 : 10*(l+3) ≤ 11*(l+2) := by omega
      have hpow := Nat.pow_le_pow_left h10 5
      rw [mul_pow,mul_pow] at hpow
      have h11 : (11:ℕ)^5 ≤ 2*10^5 := by norm_num
      have hm : 10^5*(l+3)^5 ≤ 10^5*(2*(l+2)^5) := by
        calc
          _ ≤ 11^5*(l+2)^5 := hpow
          _ ≤ (2*10^5)*(l+2)^5 := Nat.mul_le_mul_right _ h11
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hm (by norm_num)
    calc
      10^19*(l+1+2)^5 = 10^19*(l+3)^5 := by ring
      _ ≤ 10^19*(2*(l+2)^5) := Nat.mul_le_mul_left _ hstep
      _ = 2*(10^19*(l+2)^5) := by ring
      _ ≤ 2*2^l := Nat.mul_le_mul_left 2 ih
      _ = 2^(l+1) := by rw [pow_succ]; ring

private lemma finite_cutoff {n k p₁ p₂ e₁ e₂ B₁ B₂ q : ℕ}
    (hk : 0 < k) (hkn : k < n) (hlog : k^2 ≤ (Nat.log 2 n)^5)
    (hp₁ : 2≤ p₁) (hp₂ : 2≤ p₂) (hpk₁ : p₁≤ k) (hpk₂ : p₂≤ k)
    (hB₁ : 1≤B₁) (hB₂ : 1≤B₂) (hq : 0 < q)
    (hcount : k≤5*(Nat.log 2 k+1)*q)
    (hfac₁ : B₁^q≤(k-1).factorial) (hfac₂ : B₂^q≤(k-1).factorial)
    (hx₁ : n≤ p₁^e₁*B₁) (hx₁' : p₁^e₁*B₁<n+k)
    (hx₂ : n≤ p₂^e₂*B₂) (hx₂' : p₂^e₂*B₂<n+k)
    (hsep : max (p₁^e₁*B₁) (p₂^e₂*B₂) ≤
      (max (p₁^e₁*B₁) (p₂^e₂*B₂) - min (p₁^e₁*B₁) (p₂^e₂*B₂)) *
        2^(10^15*(Nat.log 2 (max p₁ p₂)+1)^2*(Nat.log 2 (max B₁ B₂)+1)*
          (Nat.log 2 (max e₁ e₂)+1))) :
    Nat.log 2 n < 2^128 ∧ k<2^320 := by
  let m := Nat.log 2 k
  let ell := Nat.log 2 n
  let l := Nat.log 2 ell
  let s := Nat.log 2 (max p₁ p₂)+1
  let b := Nat.log 2 (max B₁ B₂)+1
  let t := Nat.log 2 (max e₁ e₂)+1
  let T := 10^15*s^2*b*t
  have hn : 0 < n := by omega
  have hm : 2^m≤ k := Nat.pow_log_le_self 2 hk.ne'
  have hell : ell<2^(l+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) ell
  have hkm : 2^(m*2) ≤ k^2 := by rw [pow_mul]; exact Nat.pow_le_pow_left hm _
  have he5 : ell^5 < 2^((l+1)*5) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left hell (by decide)
  have hpow := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (hkm.trans_lt (hlog.trans_lt he5))
  have hmle : m+1≤3*(l+2) := by omega
  have hs : s≤ m+1 := by
    dsimp [s,m]
    exact Nat.add_le_add_right (Nat.log_mono_right (max_le hpk₁ hpk₂)) 1
  have hb₁ := cofactor_bits hk (by omega : 0<B₁) hq hcount hfac₁
  have hb₂ := cofactor_bits hk (by omega : 0<B₂) hq hcount hfac₂
  have hb : b≤6*(m+1)^2 := by
    dsimp [b]
    rcases le_total B₁ B₂ with h|h
    · rw [max_eq_right h]; exact hb₂
    · rw [max_eq_left h]; exact hb₁
  have he₁ := exponent_bound hn hkn hp₁ hB₁ hx₁'
  have he₂ := exponent_bound hn hkn hp₂ hB₂ hx₂'
  have he : max e₁ e₂≤ell+1 := max_le he₁ he₂
  have ht : t≤ l+2 := by
    dsimp [t]
    have he' : max e₁ e₂≤2^(l+1) := he.trans (by omega)
    have ht' := Nat.log_mono_right (b:=2) he'
    rw [Nat.log_pow (by decide : 1<2)] at ht'
    omega
  have hT : T≤(486*10^15)*(l+2)^5 := by
    calc
      T = 10^15*s^2*b*t := rfl
      _ ≤ 10^15*(3*(l+2))^2*(6*(3*(l+2))^2)*(l+2) := by
        gcongr
        · exact hs.trans hmle
        · exact hb.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hmle 2))
      _ = _ := by ring
  have hll : l+2≤(l+2)^5 := by
    calc
      l+2=(l+2)^1 := by ring
      _≤_ := Nat.pow_le_pow_right (by omega) (by decide)
  have hsmall : m+1+T≤(10^19:ℕ)*(l+2)^5 := by
    calc
      _ ≤ 3*(l+2)+(486*10^15)*(l+2)^5 := Nat.add_le_add hmle hT
      _ ≤ 3*(l+2)^5+(486*10^15)*(l+2)^5 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hll) _
      _ = (3+486*10^15)*(l+2)^5 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  let x := p₁^e₁*B₁
  let y := p₂^e₂*B₂
  have hxy : max x y-min x y < k := by
    have hmax : max x y < n+k := max_lt hx₁' hx₂'
    have hmin : n ≤ min x y := le_min hx₁ hx₂
    omega
  have hn2 : n<2^(m+1+T) := by
    calc
      n ≤ max x y := hx₁.trans (le_max_left _ _)
      _ ≤ (max x y-min x y)*2^T := hsep
      _ < k*2^T := Nat.mul_lt_mul_of_pos_right hxy (by positivity)
      _ ≤ 2^(m+1)*2^T := Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1<2) k).le
      _ = _ := (pow_add (2:ℕ) (m+1) T).symm
  have hel : ell<(10^19:ℕ)*(l+2)^5 := (Nat.log_lt_of_lt_pow hn.ne' hn2).trans_le hsmall
  have hcut : ell<2^128 := by
    by_contra! h
    have hl : 128≤ l := Nat.le_log_of_pow_le (by decide : 1<2) h
    have hel0 : ell≠0 := by omega
    have hlow : 2^l≤ell := Nat.pow_log_le_self 2 hel0
    exact (not_lt_of_ge ((polynomial_tail l hl).trans hlow)) hel
  refine ⟨hcut,?_⟩
  by_contra! h
  have h1 : (2^320:ℕ)^2 ≤ k^2 := Nat.pow_le_pow_left h _
  have h2 : ell^5 < (2^128:ℕ)^5 := Nat.pow_lt_pow_left hcut (by decide)
  have h3 : (2^320:ℕ)^2 < (2^128:ℕ)^5 := h1.trans_lt (hlog.trans_lt h2)
  rw [←pow_mul,←pow_mul] at h3
  norm_num at h3


/-- Rational three-logarithm separation, with deliberately generous integer constants. -/
def H1 : Prop := ∀ p₁ p₂ e₁ e₂ B₁ B₂ : ℕ,
  2 ≤ p₁ → 2 ≤ p₂ → 1 ≤ e₁ → 1 ≤ e₂ → 1 ≤ B₁ → 1 ≤ B₂ →
  let x := p₁^e₁*B₁
  let y := p₂^e₂*B₂
  x ≠ y →
  max x y ≤ (max x y - min x y) *
    2^(10^15*(Nat.log 2 (max p₁ p₂)+1)^2*(Nat.log 2 (max B₁ B₂)+1)*
      (Nat.log 2 (max e₁ e₂)+1))

/-- Explicit remaining finite range for both k and n (given by a binary log bound for n). -/
def H2 : Prop := ∀ n k : ℕ, 2 ^ 38 ≤ k → k < 2^320 → Nat.log 2 n < 2^128 →
    k ^ 12 < n → k ^ 2 ≤ (Nat.log 2 n) ^ 5 →
    ¬ ∃ p₁ p₂ e₁ e₂ B₁ B₂ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p₁ ≤ k ∧ p₂ ≤ k ∧
      1 ≤ e₁ ∧ 1 ≤ e₂ ∧ 1 ≤ B₁ ∧ 1 ≤ B₂ ∧ ¬ p₁ ∣ B₁ ∧ ¬ p₂ ∣ B₂ ∧
      B₁ ^ (Nat.primeCounting k / 2) ≤ Nat.factorial (k - 1) ∧
      B₂ ^ (Nat.primeCounting k / 2) ≤ Nat.factorial (k - 1) ∧
      (B₁ * B₂) ^ 4 < n ∧
      n ≤ p₁ ^ e₁ * B₁ ∧ p₁ ^ e₁ * B₁ < n + k ∧
      n ≤ p₂ ^ e₂ * B₂ ∧ p₂ ^ e₂ * B₂ < n + k ∧
      p₁ ^ e₁ * B₁ ≠ p₂ ^ e₂ * B₂

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1.H1 := by
  intro h1 h2 n k hk hkn hlog he
  obtain ⟨p₁,p₂,e₁,e₂,B₁,B₂,hp₁,hp₂,hne,hpk₁,hpk₂,he₁,he₂,hB₁,hB₂,
      hd₁,hd₂,hfac₁,hfac₂,hBprod,hx₁,hx₁',hx₂,hx₂',hneq⟩ := he
  have hkpos : 0<k := (by norm_num : 0<2^38).trans_le hk
  have hkn' : k<n := by
    calc
      k = k^1 := by ring
      _ ≤ k^12 := Nat.pow_le_pow_right hkpos (by decide)
      _ < n := hkn
  have hpcount := OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1.primeCounting_ge_div k hk
  let q := Nat.primeCounting k/2
  have hle : Nat.primeCounting k/4≤q := by dsimp [q]; omega
  have hcount : k≤5*(Nat.log 2 k+1)*q := hpcount.trans (Nat.mul_le_mul_left _ hle)
  have hq : 0<q := by
    by_contra! h
    have hq0 : q=0 := by omega
    rw [hq0,mul_zero] at hcount
    omega
  have hsep := h1 p₁ p₂ e₁ e₂ B₁ B₂ hp₁.two_le hp₂.two_le he₁ he₂ hB₁ hB₂ hneq
  obtain ⟨hncut,hkcut⟩ := finite_cutoff hkpos hkn' hlog hp₁.two_le hp₂.two_le hpk₁ hpk₂
    hB₁ hB₂ hq hcount hfac₁ hfac₂ hx₁ hx₁' hx₂ hx₂' hsep
  exact h2 n k hk hkcut hncut hkn hlog ⟨p₁,p₂,e₁,e₂,B₁,B₂,hp₁,hp₂,hne,hpk₁,hpk₂,
    he₁,he₂,hB₁,hB₂,hd₁,hd₂,hfac₁,hfac₂,hBprod,hx₁,hx₁',hx₂,hx₂',hneq⟩

end OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R1
