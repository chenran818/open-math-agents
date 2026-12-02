import OMAReductions.R_mo_432432_R1
import Mathlib.NumberTheory.Pell

/-! The square quadratic branch reduces to two adjacent Pell-coordinate
products. Four exact periodic sieves remove most indices. -/
namespace OMA.R_mo_432432_R1_H2_R1
open Pell Pell.Solution₁
open OMA.R_mo_432432_R1

private theorem pair_mul_congr {M : ℤ} {a b c d : Pell.Solution₁ 3}
    (hx : a.x ≡ b.x [ZMOD M]) (hy : a.y ≡ b.y [ZMOD M])
    (hx' : c.x ≡ d.x [ZMOD M]) (hy' : c.y ≡ d.y [ZMOD M]) :
    (a*c).x ≡ (b*d).x [ZMOD M] ∧ (a*c).y ≡ (b*d).y [ZMOD M] := by
  constructor
  · rw [Pell.Solution₁.x_mul,Pell.Solution₁.x_mul]
    exact (hx.mul hx').add ((Int.ModEq.refl 3).mul (hy.mul hy'))
  · rw [Pell.Solution₁.y_mul,Pell.Solution₁.y_mul]
    exact (hx.mul hy').add (hy.mul hx')

private theorem periodic_components (F : Pell.Solution₁ 3) (M : ℤ) (N : ℕ)
    (hx : (F^N).x ≡ (1 : Pell.Solution₁ 3).x [ZMOD M])
    (hy : (F^N).y ≡ (1 : Pell.Solution₁ 3).y [ZMOD M]) (t : ℕ) :
    (F^t).x ≡ (F^(t%N)).x [ZMOD M] ∧
      (F^t).y ≡ (F^(t%N)).y [ZMOD M] := by
  have hpow (q : ℕ) :
      (F^(N*q)).x ≡ (1 : Pell.Solution₁ 3).x [ZMOD M] ∧
      (F^(N*q)).y ≡ (1 : Pell.Solution₁ 3).y [ZMOD M] := by
    induction q with
    | zero => simp [Int.ModEq]
    | succ q ih =>
      simpa only [Nat.mul_succ,pow_add,mul_one] using pair_mul_congr ih.1 ih.2 hx hy
  have h := hpow (t/N)
  have he : F^t = F^(t%N)*F^(N*(t/N)) := by rw [←pow_add,Nat.mod_add_div]
  rw [he]
  simpa only [mul_one] using pair_mul_congr
      (Int.ModEq.refl (F^(t%N)).x) (Int.ModEq.refl (F^(t%N)).y) h.1 h.2

private theorem sieve (F : Pell.Solution₁ 3) (p N : ℕ) (hN : 0 < N) (t : ℕ)
    (side : Bool) (bad : List ℕ)
    (hx : (F^N).x ≡ (1 : Pell.Solution₁ 3).x [ZMOD (p:ℤ)^2])
    (hy : (F^N).y ≡ (1 : Pell.Solution₁ 3).y [ZMOD (p:ℤ)^2])
    (cert : ∀ i : Fin N, i.val ∈ bad →
      let z := if side then (F^i.val).x*(F^(i.val+1)).y else (F^i.val).y*(F^(i.val+1)).x
      (p:ℤ) ∣ z ∧ ¬ (p:ℤ)^2 ∣ z)
    (hpow :
      let z := if side then (F^t).x*(F^(t+1)).y else (F^t).y*(F^(t+1)).x
      (p:ℤ) ∣ z → (p:ℤ)^2 ∣ z) :
    t % N ∉ bad := by
  intro hbad
  let i : Fin N := ⟨t%N,Nat.mod_lt t hN⟩
  obtain ⟨hp,hnot⟩ := cert i hbad
  let z := if side then (F^t).x*(F^(t+1)).y else (F^t).y*(F^(t+1)).x
  let z' := if side then (F^i.val).x*(F^(i.val+1)).y else (F^i.val).y*(F^(i.val+1)).x
  have h := periodic_components F ((p:ℤ)^2) N hx hy t
  have hnext : (F^(t+1)).x ≡ (F^(i.val+1)).x [ZMOD (p:ℤ)^2] ∧
      (F^(t+1)).y ≡ (F^(i.val+1)).y [ZMOD (p:ℤ)^2] := by
    rw [pow_succ,pow_succ]
    exact pair_mul_congr h.1 h.2 (Int.ModEq.refl _) (Int.ModEq.refl _)
  have hmod : z ≡ z' [ZMOD (p:ℤ)^2] := by
    cases side
    · exact h.2.mul hnext.1
    · exact h.1.mul hnext.2
  have hd := Int.modEq_iff_dvd.mp hmod
  have hdp : (p:ℤ) ∣ z'-z := (dvd_pow_self _ (by decide : 2≠0)).trans hd
  have hpz : (p:ℤ) ∣ z := by
    rw [show z=z'-(z'-z) by ring]
    exact dvd_sub hp hdp
  have hps := hpow hpz
  apply hnot
  change (p:ℤ)^2 ∣ z'
  rw [show z'=z+(z'-z) by ring]
  exact dvd_add hps hd

private theorem pair_powerful {a b : ℤ}
    (hcop : ∀ p : ℕ, p.Prime → p≠2 → (p:ℤ)∣a → (p:ℤ)∣b → False)
    (hpow : ∀ p : ℕ, p.Prime → p≠3 → (p:ℤ) ∣ a*b → (p:ℤ)^2 ∣ a*b) :
    (∀ p : ℕ, p.Prime → p≠2 → p≠3 → (p:ℤ)∣a → (p:ℤ)^2∣a) ∧
    (∀ p : ℕ, p.Prime → p≠2 → p≠3 → (p:ℤ)∣b → (p:ℤ)^2∣b) := by
  constructor
  · intro p hp hp2 hp3 ha
    apply prime_dvd_factor_coprime p hp a b _ (hpow p hp hp3) ha
    intro q hq hqa hqb he
    subst q
    exact hcop p hp hp2 hqa hqb
  · intro p hp hp2 hp3 hb
    apply prime_dvd_factor_coprime p hp b a _ _ hb
    · intro q hq hqb hqa he
      subst q
      exact hcop p hp hp2 hqa hqb
    · intro h
      rw [mul_comm b a] at h ⊢
      exact hpow p hp hp3 h

private theorem no_common_pell {a b : ℤ} (hP : a^2-3*b^2=1)
    {p : ℕ} (hp : p.Prime) (ha : (p:ℤ)∣a) (hb : (p:ℤ)∣b) : False := by
  have h : (p:ℤ) ∣ 1 := hP ▸ dvd_sub (dvd_pow ha (by decide : 2≠0))
    (dvd_mul_of_dvd_right (dvd_pow hb (by decide : 2≠0)) 3)
  have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp (by exact h)
  exact hp.ne_one (Nat.dvd_one.mp hp1)

private theorem two_not_dvd {p : ℕ} (hp : p.Prime) (hp2 : p≠2) : ¬(p:ℤ)∣2 := by
  intro h
  have hd : p∣2 := Int.natCast_dvd_natCast.mp (by exact h)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)

/-- Residual positive Pell product, with four exact modular exclusions. -/
def H1 : Prop := ∀ t : ℕ, 2 ≤ t →
  t%15 ∉ ([2,5,8,11] : List ℕ) →
  t%56 ∉ ([2,3,6,7,10,11,15,18,19,22,23,26,30,31,34,35,38,39,43,46,47,50,51,54] : List ℕ) →
  t%110 ∉ ([4,9,14,19,24,29,34,39,44,49,59,64,69,74,79,84,89,94,99,104] : List ℕ) →
  t%156 ∉ ([3,5,9,11,15,17,21,23,27,29,33,35,41,45,47,51,53,57,59,63,65,69,71,75,81,83,87,89,93,95,99,101,105,107,111,113,119,123,125,129,131,135,137,141,143,147,149,153] : List ℕ) →
  let F := Pell.Solution₁.mk (d:=3) 2 1 (by decide)
  let a := (F^t).x
  let b := (F^(t+1)).y
  (∀ p : ℕ, p.Prime → p≠2 → p≠3 → (p:ℤ)∣a → (p:ℤ)^2∣a) →
  (∀ p : ℕ, p.Prime → p≠2 → p≠3 → (p:ℤ)∣b → (p:ℤ)^2∣b) → False

/-- Residual negative Pell product, with four exact modular exclusions. -/
def H2 : Prop := ∀ t : ℕ, 2 ≤ t →
  t%15 ∉ ([3,6,9,12] : List ℕ) →
  t%56 ∉ ([1,4,5,8,9,12,16,17,20,21,24,25,29,32,33,36,37,40,44,45,48,49,52,53] : List ℕ) →
  t%110 ∉ ([5,10,15,20,25,30,35,40,45,50,60,65,70,75,80,85,90,95,100,105] : List ℕ) →
  t%156 ∉ ([2,6,8,12,14,18,20,24,26,30,32,36,42,44,48,50,54,56,60,62,66,68,72,74,80,84,86,90,92,96,98,102,104,108,110,114,120,122,126,128,132,134,138,140,144,146,150,152] : List ℕ) →
  let F := Pell.Solution₁.mk (d:=3) 2 1 (by decide)
  let a := (F^t).y
  let b := (F^(t+1)).x
  (∀ p : ℕ, p.Prime → p≠2 → p≠3 → (p:ℤ)∣a → (p:ℤ)^2∣a) →
  (∀ p : ℕ, p.Prime → p≠2 → p≠3 → (p:ℤ)∣b → (p:ℤ)^2∣b) → False

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_mo_432432_R1.H2 := by
  intro h1 h2 k hk0 hk1 hk8 hpow hsq
  obtain ⟨u,hu⟩ := hsq
  let F := Pell.Solution₁.mk (d:=3) 2 1 (by decide)
  have hF : Pell.IsFundamental F := by
    refine ⟨by decide,by decide,?_⟩
    intro b hb
    change 2 ≤ b.x
    omega
  have hu0 : 0 < (u:ℤ) := by
    have hu' : 0 ≤ (u:ℤ) := by positivity
    by_contra! hh
    have hzero : (u:ℤ) = 0 := by omega
    rw [hzero] at hu
    nlinarith [sq_nonneg (2*k-1)]
  let a := Pell.Solution₁.mk (d:=3) (2*(u:ℤ)) |2*k-1| (by
    rw [sq_abs]
    nlinarith only [hu])
  obtain ⟨j,hj⟩ := hF.eq_pow_of_nonneg (a:=a) (by change 0 < 2*(u:ℤ); omega)
    (by change 0 ≤ |2*k-1|; positivity)
  have hpar (i : ℕ) : (F^i).x%2 = ((i:ℤ)+1)%2 ∧ (F^i).y%2 = (i:ℤ)%2 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [pow_succ,Pell.Solution₁.x_mul,Pell.Solution₁.y_mul]
      simp only [Nat.cast_succ]
      change ((F^i).x*2+3*((F^i).y*1))%2 = ((i:ℤ)+1+1)%2 ∧
        ((F^i).x*1+(F^i).y*2)%2 = ((i:ℤ)+1)%2
      obtain ⟨hx,hy⟩ := ih
      constructor <;> omega
  have hx : (F^j).x = 2*(u:ℤ) := by rw [←hj]; rfl
  have hy : (F^j).y = |2*k-1| := by rw [←hj]; rfl
  have hjodd : j%2=1 := by
    have h := (hpar j).1
    rw [hx] at h
    omega
  let t := j/2
  have hj' : j = 2*t+1 := by dsimp [t]; omega
  rw [hj'] at hy
  let A := (F^t).x
  let B := (F^t).y
  let C := (F^(t+1)).x
  let D := (F^(t+1)).y
  have hpell : A^2-3*B^2=1 := (F^t).prop
  have hC : C=2*A+3*B := by dsimp [C,A,B]; rw [pow_succ,Pell.Solution₁.x_mul]; simp [F]; ring
  have hD : D=A+2*B := by dsimp [D,A,B]; rw [pow_succ,Pell.Solution₁.y_mul]; simp [F]; ring
  have he : F^(2*t+1) = F^t*F^(t+1) := by rw [←pow_add]; congr 1; omega
  have hy' : A*D+B*C = |2*k-1| := by
    rw [he,Pell.Solution₁.y_mul] at hy
    exact hy
  have hcop1 : ∀ p : ℕ, p.Prime → p≠2 → (p:ℤ)∣A → (p:ℤ)∣D → False := by
    intro p hp hp2 ha hd
    have hb2 : (p:ℤ)∣2*B := by
      rw [hD] at hd
      have h := dvd_sub hd ha
      simpa using h
    rcases prime_dvd_mul_int hp hb2 with hp2' | hb
    · exact two_not_dvd hp hp2 hp2'
    · exact no_common_pell hpell hp ha hb
  have hcop2 : ∀ p : ℕ, p.Prime → p≠2 → (p:ℤ)∣B → (p:ℤ)∣C → False := by
    intro p hp hp2 hb hc
    rw [hC] at hc
    have ha2 : (p:ℤ)∣2*A := by
      have h := dvd_sub hc (dvd_mul_of_dvd_right hb 3)
      simpa using h
    rcases prime_dvd_mul_int hp ha2 with hp2' | ha
    · exact two_not_dvd hp hp2 hp2'
    · exact no_common_pell hpell hp ha hb
  by_cases hpos : 0 < k
  · rw [abs_of_nonneg (by omega : 0 ≤ 2*k-1)] at hy'
    have hk : k=A*D := by
      rw [hD]
      rw [hC,hD] at hy'
      nlinarith only [hy',hpell]
    have ht : 2 ≤ t := by
      by_contra! h
      have ht0 : t=0 ∨ t=1 := by omega
      rcases ht0 with ht0 | ht1
      · have hh : A*D=1 := by dsimp [A,D]; rw [ht0]; decide
        exact hk1 (hk.trans hh)
      · have hh : A*D=8 := by dsimp [A,D]; rw [ht1]; decide
        exact hk8 (hk.trans hh)
    have hprod : ∀ p : ℕ, p.Prime → p≠3 → (p:ℤ)∣A*D → (p:ℤ)^2∣A*D := by
      rw [← hk]
      exact hpow
    obtain ⟨ha,hd⟩ := pair_powerful hcop1 hprod
    apply h1 t ht
    · exact sieve F 5 15 (by decide) t true [2,5,8,11]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (hprod 5 (by decide) (by decide))
    · exact sieve F 7 56 (by decide) t true [2,3,6,7,10,11,15,18,19,22,23,26,30,31,34,35,38,39,43,46,47,50,51,54]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (hprod 7 (by decide) (by decide))
    · exact sieve F 11 110 (by decide) t true [4,9,14,19,24,29,34,39,44,49,59,64,69,74,79,84,89,94,99,104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (hprod 11 (by decide) (by decide))
    · exact sieve F 13 156 (by decide) t true [3,5,9,11,15,17,21,23,27,29,33,35,41,45,47,51,53,57,59,63,65,69,71,75,81,83,87,89,93,95,99,101,105,107,111,113,119,123,125,129,131,135,137,141,143,147,149,153]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (hprod 13 (by decide) (by decide))
    · exact ha
    · exact hd
  · rw [abs_of_nonpos (by omega : 2*k-1≤0)] at hy'
    have hk : k=-(B*C) := by
      rw [hC]
      rw [hC,hD] at hy'
      nlinarith only [hy',hpell]
    have hprod : ∀ p : ℕ, p.Prime → p≠3 → (p:ℤ)∣B*C → (p:ℤ)^2∣B*C := by
      intro p hp hp3 h
      have hh : (p:ℤ)∣k := by rw [hk]; exact dvd_neg.mpr h
      have hs := hpow p hp hp3 hh
      rw [hk] at hs
      exact dvd_neg.mp hs
    have ht : 2 ≤ t := by
      by_contra! h
      have ht0 : t=0 ∨ t=1 := by omega
      rcases ht0 with ht0 | ht1
      · have hh : B*C=0 := by dsimp [B,C]; rw [ht0]; decide
        exact hk0 (by omega)
      · have hh : B*C=7 := by dsimp [B,C]; rw [ht1]; decide
        have hb7 := hprod 7 (by decide) (by decide)
        rw [hh] at hb7
        norm_num at hb7
    obtain ⟨ha,hd⟩ := pair_powerful hcop2 hprod
    apply h2 t ht
    · exact sieve F 5 15 (by decide) t false [3,6,9,12]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (hprod 5 (by decide) (by decide))
    · exact sieve F 7 56 (by decide) t false [1,4,5,8,9,12,16,17,20,21,24,25,29,32,33,36,37,40,44,45,48,49,52,53]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (hprod 7 (by decide) (by decide))
    · exact sieve F 11 110 (by decide) t false [5,10,15,20,25,30,35,40,45,50,60,65,70,75,80,85,90,95,100,105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (hprod 11 (by decide) (by decide))
    · exact sieve F 13 156 (by decide) t false [2,6,8,12,14,18,20,24,26,30,32,36,42,44,48,50,54,56,60,62,66,68,72,74,80,84,86,90,92,96,98,102,104,108,110,114,120,122,126,128,132,134,138,140,144,146,150,152]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (hprod 13 (by decide) (by decide))
    · exact ha
    · exact hd

end OMA.R_mo_432432_R1_H2_R1
