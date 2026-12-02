import OMAStatements.S_oeis_a257480

-- Credit: @chenran818
-- S is the exact first return of the odd Collatz map F to 1 mod 4.
-- For the standard compressed map T, every positive starting value
-- below 65536 other than 1 has a kernel-checked descent. The affine
-- parity-prefix formula reduces larger starting values to 2114 hard
-- residues mod 65536 (3.226%); all other residue classes descend in at
-- most 16 compressed steps. Multiples of three reduce to nonmultiples.
-- The remaining dynamical obstructions, unbounded orbits and nontrivial
-- cycles with a hard minimum, are separated.

namespace OMA.R_oeis_a257480_R2
open OMA.S_oeis_a257480

/-- Only nonmultiples of three in the hard residue classes need a boundedness proof. -/
def H1 : Prop :=
  let T : ℕ → ℕ := fun n => if n%2=0 then n/2 else (3*n+1)/2
  ∀ n : ℕ, 65536 ≤ n → n%3≠0 →
    (∀ k : ℕ, k ≤ 16 → 65536+n%65536 ≤ T^[k] (65536+n%65536)) →
      ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- A nontrivial cycle could only have its minimum in a hard residue class. -/
def H2 : Prop :=
  let T : ℕ → ℕ := fun n => if n%2=0 then n/2 else (3*n+1)/2
  ∀ n : ℕ, 65536 ≤ n → n%3≠0 →
    (∀ k : ℕ, k ≤ 16 → 65536+n%65536 ≤ T^[k] (65536+n%65536)) →
    (∀ k : ℕ, n ≤ T^[k] n) → ∀ p : ℕ, 0 < p → T^[p] n ≠ n

open Function
lemma odd_part_info (x:ℕ) :
    0 < x → 0 < x / 2^x.factorization 2 ∧
    (x / 2^x.factorization 2)%2=1 ∧
    2^x.factorization 2*(x / 2^x.factorization 2)=x := by
  intro hx
  refine ⟨Nat.ordCompl_pos 2 (by omega),?_,Nat.ordProj_mul_ordCompl_eq_self x 2⟩
  have h : ¬ 2 ∣ x / 2^x.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  rw [Nat.dvd_iff_mod_eq_zero] at h
  omega

lemma F_info (x:ℕ) : 0 < F x ∧ F x%2=1 ∧
    2^(3*x+1).factorization 2*F x=3*x+1 := odd_part_info _ (by omega)

lemma factor_of_odd (r t:ℕ) (ht:t%2=1) : (2^r*t).factorization 2=r := by
  have ht0: t≠0 := by omega
  have hdiv : ¬ 2 ∣ t := by rw [Nat.dvd_iff_mod_eq_zero];omega
  have hz : t.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd hdiv
  rw [Nat.factorization_mul (by positivity) ht0]
  simp [Nat.prime_two.factorization_self,hz]

lemma odd_part_of (r t:ℕ) (ht:t%2=1) : (2^r*t)/2^(2^r*t).factorization 2=t := by
  rw [factor_of_odd r t ht]
  exact Nat.mul_div_cancel_left _ (by positivity)

lemma tail_step {r t w:ℕ} (ht:0 < t) (h:w+1=2^(r+2)*t) :
    F w+1=2^(r+1)*(3*t) := by
  let v:=2^(r+1)*t
  have hv : 0 < v := by dsimp [v];positivity
  have hw : w+1=2*v := by rw [h];dsimp [v];rw [pow_succ];ring
  have hp : 3*w+1=2*(3*v-1) := by omega
  have he : 2 ∣ v := by
    dsimp [v]
    rw [pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hodd : (3*v-1)%2=1 := by
    obtain ⟨m,hm⟩:=he
    rw [hm] at hv ⊢
    omega
  unfold F
  rw [hp,show (2:ℕ)*(3*v-1)=2^1*(3*v-1) by norm_num,odd_part_of 1 _ hodd]
  have hh:3*v=2^(r+1)*(3*t) := by dsimp [v];ring
  omega

lemma tail_run (r t w:ℕ) (ht:0 < t) (hw:w+1=2^(r+1)*t) :
    F^[r] w+1=2*3^r*t ∧ ∀ j, j<r → (F^[j] w)%4=3 := by
  induction r generalizing t w with
  | zero =>
    refine ⟨?_,?_⟩
    · simpa using hw
    · intro j hj;omega
  | succ r ih =>
    have hstep:=tail_step ht hw
    obtain ⟨h1,h2⟩:=ih (3*t) (F w) (by omega) hstep
    constructor
    · rw [Function.iterate_succ_apply,h1,pow_succ]
      ring
    · intro j hj
      cases j with
      | zero =>
        simp only [Function.iterate_zero_apply]
        have hdiv:4 ∣ w+1 := by
          rw [hw,show (r+1+1:ℕ)=r+2 by omega,pow_add]
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        omega
      | succ j =>
        rw [Function.iterate_succ_apply]
        exact h2 j (by omega)

lemma S_return (n:ℕ) (hn:1 ≤ n) :
    1 ≤ S n ∧
    F^[ (1+F (4*n-3)).factorization 2 ] (4*n-3)=4*S n-3 ∧
    0 < (1+F (4*n-3)).factorization 2 ∧
    ∀ k, 0 < k → k < (1+F (4*n-3)).factorization 2 → (F^[k] (4*n-3))%4=3 := by
  let x:=4*n-3
  let w:=F x
  let y:=1+w
  let a:=y.factorization 2
  let t:=y/2^a
  have hF:=F_info x
  have hY : 0 < y := by dsimp [y];omega
  have hInfo:=odd_part_info y hY
  have ht:0 < t := hInfo.1
  have hodd:t%2=1 := hInfo.2.1
  have hmul : 2^a*t=y := hInfo.2.2
  have hyEven : 2 ∣ y := by dsimp [y,w];rw [Nat.dvd_iff_mod_eq_zero];omega
  have ha : 1 ≤ a := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega : y≠0)).mp hyEven
  obtain ⟨r,hr⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  change a=r+1 at hr
  have hrw : w+1=2^(r+1)*t := by rw [←hr,hmul];dsimp [y];omega
  obtain ⟨h1,h2⟩:=tail_run r t w ht hrw
  have hs : S n=(3+3*(3^r*t))/6 := by
    change (3+3^a*t)/6=_
    rw [hr,pow_succ]
    congr 1
    ring
  have hodd' : (3^r*t)%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod]
    simp [hodd]
  have hS : 2*S n=1+3^r*t := by rw [hs];omega
  have hSpos:1 ≤ S n := by omega
  change 1 ≤ S n ∧ F^[a] x=4*S n-3 ∧ 0 < a ∧
    ∀ k, 0 < k → k < a → (F^[k] x)%4=3
  refine ⟨hSpos,?_,by omega,?_⟩
  · rw [hr,Function.iterate_succ_apply]
    change F^[r] w=4*S n-3
    rw [mul_assoc] at h1
    omega
  · intro k hk hka
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    rw [Function.iterate_succ_apply]
    exact h2 j (by omega)


lemma F_to_S (k:ℕ) (n:ℕ) (hn:1 ≤ n) (hk:F^[k] (4*n-3)=1) :
    ∃ j, S^[j] n=1 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases hz:k=0
    · subst k
      simp only [iterate_zero_apply] at hk
      exact ⟨0,by simp;omega⟩
    obtain ⟨hs,hret,ha,hinter⟩:=S_return n hn
    let a:ℕ:=(1+F (4*n-3)).factorization 2
    have hka:a ≤ k := by
      by_contra! hbad
      have hh:=hinter k (by omega) hbad
      rw [hk] at hh
      norm_num at hh
    have hnext : F^[k-a] (4*S n-3)=1 := by
      rw [←hret,←iterate_add_apply,show k-a+a=k by omega]
      exact hk
    obtain ⟨j,hj⟩:=ih (k-a) (by omega) (S n) hs hnext
    exact ⟨j+1,by rw [iterate_succ_apply];exact hj⟩

lemma S_shortcut (n:ℕ) (hn:1 ≤ n) : S (4*n-2)=S n := by
  have he : 3*(4*(4*n-2)-3)+1=4*(3*(4*n-3)+1) := by omega
  have hF : F (4*(4*n-2)-3)=F (4*n-3) := by
    unfold F
    rw [he]
    change _ = _
    have hh:=Nat.ordCompl_mul 4 (3*(4*n-3)+1) 2
    change (4*(3*(4*n-3)+1))/2^(4*(3*(4*n-3)+1)).factorization 2 =
      (4/2^(4:ℕ).factorization 2)*((3*(4*n-3)+1)/2^(3*(4*n-3)+1).factorization 2) at hh
    rw [hh,show (4:ℕ)/2^(4:ℕ).factorization 2=1 from odd_part_of 2 1 (by decide),one_mul]
  simp [S,hF]


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checkedFinite :
  let T (n:ℕ) : ℕ := if n%2=0 then n/2 else (3*n+1)/2
  let stop (n:ℕ) : ℕ→ℕ→ℕ :=
    Nat.rec (fun _=>0) (fun _ rec x=>if x<n then 0 else 1+rec (T x))
  ∀ a b:Fin 256, let n:ℕ:=256*a.val+b.val
    1 < n → T^[stop n 256 n] n<n := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checkedHardCount :
  let T (n:ℕ) : ℕ := if n%2=0 then n/2 else (3*n+1)/2
  let desc (n:ℕ) : ℕ→ℕ→Bool :=
    Nat.rec (fun x=>decide (x<n)) (fun _ rec x=>if x<n then true else rec (T x))
  (List.range 65536).countP (fun r => !(desc (65536+r) 16 (65536+r)))=2114 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checkedSmall :
    let T : ℕ→ℕ := fun n => if n%2=0 then n/2 else (3*n+1)/2
    ∀ n:ℕ, n<65536 → 1 < n → ∃ k, T^[k] n<n := by
  intro T n hn hn1
  let a:Fin 256:=⟨n/256,by omega⟩
  let b:Fin 256:=⟨n%256,by omega⟩
  have hEq:256*a.val+b.val=n := by dsimp [a,b];omega
  have hlt:1 < 256*a.val+b.val := by omega
  have h:=checkedFinite a b hlt
  have he : ∃ k, T^[k] (256*a.val+b.val)<256*a.val+b.val := ⟨_,h⟩
  rw [hEq] at he
  exact he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem compressed_core (T:ℕ→ℕ)
    (hT : ∀ n, T n = if n%2=0 then n/2 else (3*n+1)/2)
    (hsmall : ∀ n:ℕ, n<65536 → 1 < n → ∃ k, T^[k] n<n)
    (hbound : ∀ n:ℕ,65536 ≤ n → n%3≠0 →
      (∀ k:ℕ,k≤16 → 65536+n%65536 ≤ T^[k] (65536+n%65536)) →
      ∃ B:ℕ,∀ k,T^[k] n≤B)
    (hcycle : ∀ n:ℕ,65536 ≤ n → n%3≠0 →
      (∀ k:ℕ,k≤16 → 65536+n%65536 ≤ T^[k] (65536+n%65536)) →
      (∀ k,n ≤ T^[k] n) → ∀ p:ℕ,0 < p → T^[p] n≠n) :
    ∀ n:ℕ,1 ≤ n → ∃ k,S^[k] n=1 := by
  have T_even (n:ℕ) : T (2*n)=n := by simp [hT,Nat.mul_mod]

  have T_pos {n:ℕ} (hn:0 < n) : 0 < T n := by rw [hT];split <;> omega

  have T_halve (k r t:ℕ) : T^[k] (2^(k+r)*t)=2^r*t := by
    induction k with
    | zero => simp
    | succ k ih =>
      have heq:(2:ℕ)^(k+1+r)*t=2*(2^(k+r)*t) := by
        rw [show k+1+r=k+r+1 by omega,pow_succ]
        ring
      rw [heq,iterate_succ_apply,T_even]
      exact ih

  have F_T (x:ℕ) (hx:x%2=1) :
      T^[ (3*x+1).factorization 2 ] x=F x ∧ 0 < (3*x+1).factorization 2 ∧
        ∀ k, 0 < k → k < (3*x+1).factorization 2 → (T^[k] x)%2=0 := by
    let a:ℕ:=(3*x+1).factorization 2
    have hdiv:2∣3*x+1 := by rw [Nat.dvd_iff_mod_eq_zero];omega
    have ha:1 ≤ a := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp hdiv
    obtain ⟨r,hr⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    change a=r+1 at hr
    have hdec := (F_info x).2.2
    change 2^a*F x=3*x+1 at hdec
    have heq : 3*x+1=2*(2^r*F x) := by rw [←hdec,hr,pow_succ];ring
    have hTx:T x=2^r*F x := by rw [hT];rw [if_neg (by omega),heq];omega
    change T^[a] x=F x ∧ 0 < a ∧ ∀ k,0 < k → k < a → (T^[k] x)%2=0
    refine ⟨?_,by omega,?_⟩
    · rw [hr,iterate_succ_apply,hTx]
      simpa using T_halve r 0 (F x)
    · intro k hk hka
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0)
      have hj:j < r := by omega
      rw [iterate_succ_apply,hTx,show r=j+(r-j) by omega,T_halve]
      have he:2∣2^(r-j)*F x := by
        obtain ⟨b,hb⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : r-j≠0)
        rw [hb,pow_succ]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact Nat.dvd_iff_mod_eq_zero.mp he

  have T_to_F (k x:ℕ) (hx:x%2=1) (hk:T^[k] x=1) :
      ∃ j, F^[j] x=1 := by
    induction k using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases hz:k=0
      · subst k;exact ⟨0,hk⟩
      let a:ℕ:=(3*x+1).factorization 2
      obtain ⟨hret,ha,hinter⟩:=F_T x hx
      have hka:a ≤ k := by
        by_contra! hh
        have h:=hinter k (by omega) hh
        rw [hk] at h
        norm_num at h
      have ht:T^[k-a] (F x)=1 := by rw [←hret,←iterate_add_apply,show k-a+a=k by omega];exact hk
      obtain ⟨j,hj⟩:=ih (k-a) (by omega) (F x) (F_info x).2.1 ht
      exact ⟨j+1,by rw [iterate_succ_apply];exact hj⟩

  have compressed_suffices (hT:∀ x:ℕ,0 < x → ∃ k,T^[k] x=1) :
      ∀ n:ℕ,1 ≤ n → ∃ j,S^[j] n=1 := by
    intro n hn
    obtain ⟨k,hk⟩:=hT (4*n-3) (by omega)
    obtain ⟨r,hr⟩:=T_to_F k (4*n-3) (by omega) hk
    exact F_to_S r n hn hr


  have T_shift (r m:ℕ) :
      T (2*m+r)=(if r%2=0 then 1 else 3)*m+T r := by
    simp only [hT]
    by_cases hr:r%2=0
    · have hh:(2*m+r)%2=0 := by omega
      simp only [hr,hh,if_true,one_mul]
      omega
    · have hh:(2*m+r)%2≠0 := by omega
      simp only [hr,hh,if_false]
      omega

  have T_lower (r:ℕ) : (if r%2=0 then 1 else 3)*r ≤ 2*T r := by
    rw [hT]
    split <;> omega

  have affine (k r:ℕ) : ∃ A:ℕ, 0 < A ∧
      (∀ q:ℕ,T^[k] (2^k*q+r)=A*q+T^[k] r) ∧
      A*r ≤ 2^k*T^[k] r := by
    induction k generalizing r with
    | zero => exact ⟨1,by decide,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨A,hA,hform,hbound⟩:=ih (T r)
      let c:=if r%2=0 then 1 else 3
      have hc : 0 < c := by dsimp [c];split <;> decide
      refine ⟨A*c,Nat.mul_pos hA hc,?_,?_⟩
      · intro q
        rw [iterate_succ_apply,show (2:ℕ)^(k+1)*q+r=2*(2^k*q)+r by rw [pow_succ];ring,T_shift]
        change T^[k] (c*(2^k*q)+T r)=(A*c)*q+T^[k+1] r
        rw [show c*(2^k*q)=2^k*(c*q) by ring,hform,iterate_succ_apply]
        ring
      · rw [iterate_succ_apply]
        have hl:=T_lower r
        change c*r≤2*T r at hl
        calc
          _ = A*(c*r) := by ring
          _ ≤ A*(2*T r) := Nat.mul_le_mul_left _ hl
          _ = 2*(A*T r) := by ring
          _ ≤ 2*(2^k*T^[k] (T r)) := Nat.mul_le_mul_left _ hbound
          _ = _ := by rw [pow_succ];ring

  have affine_sample_descends (K k r q:ℕ) (hk:k≤K) (hq:1≤q)
      (h:T^[k] (2^K+r)<2^K+r) :
      T^[k] (2^K*q+r)<2^K*q+r := by
    obtain ⟨A,hA,hform,hbound⟩:=affine k r
    let B:=A*2^(K-k)
    have hpow:(2:ℕ)^K=2^k*2^(K-k) := by rw [←pow_add];congr 1;omega
    have hform' (v:ℕ) : T^[k] (2^K*v+r)=B*v+T^[k] r := by
      rw [hpow,show (2:ℕ)^k*2^(K-k)*v=2^k*(2^(K-k)*v) by ring,hform]
      dsimp [B]
      ring
    have hsmall : B+T^[k] r<2^K+r := by
      have hh:=hform' 1
      simp only [mul_one] at hh
      rw [←hh]
      exact h
    have hAl : A<2^k := by
      by_contra! ha
      have hb : 2^k*r≤2^k*T^[k] r := (Nat.mul_le_mul_right _ ha).trans hbound
      have hr:r≤T^[k] r := Nat.le_of_mul_le_mul_left hb (by positivity)
      have hB : 2^K≤B := by rw [hpow];exact Nat.mul_le_mul_right _ ha
      omega
    have hB : B≤2^K := by rw [hpow];exact Nat.mul_le_mul_right _ hAl.le
    rw [hform']
    obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
    rw [Nat.succ_eq_add_one,mul_add,mul_add,mul_one,mul_one]
    have hv:=Nat.mul_le_mul_right v hB
    omega

  have residue_descent (K n k:ℕ) (hk:k≤K) (hn:2^K≤n)
      (h:T^[k] (2^K+n%2^K)<2^K+n%2^K) : T^[k] n<n := by
    let q:=n/(2^K)
    have hq:1≤q := Nat.div_pos hn (by positivity)
    have heq:2^K*q+n%2^K=n := Nat.div_add_mod n _
    have hh:=affine_sample_descends K k (n%2^K) q hk hq h
    simpa only [heq] using hh

  have T_mod3 {n:ℕ} (hn:n%3≠0) : T n%3≠0 := by
    rw [hT]
    split <;> omega

  have T_odd_mod3 {n:ℕ} (hn:n%2=1) : T n%3=2 := by
    rw [hT]
    rw [if_neg (by omega)]
    omega

  have iter_pos {n:ℕ} (hn:0 < n) (k:ℕ) : 0 < T^[k] n := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [iterate_succ_apply']
      exact T_pos ih

  have iter_mod3 {n:ℕ} (hn:n%3≠0) (k:ℕ) : (T^[k] n)%3≠0 := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [iterate_succ_apply']
      exact T_mod3 ih

  have oddpart_reaches (n:ℕ) (hn:0 < n) : ∃ k, 0 < T^[k] n ∧ (T^[k] n)%2=1 := by
    obtain ⟨ht,ho,he⟩:=odd_part_info n hn
    let a:=n.factorization 2
    let t:=n/2^a
    have hh:=T_halve a 0 t
    have hEq:2^a*t=n := he
    have hT:T^[a] n=t := by simpa [hEq] using hh
    exact ⟨a,by rw [hT];exact ht,by rw [hT];exact ho⟩


  let Hard (n:ℕ) : Prop :=
    ∀ k:ℕ, k≤16 → 65536+n%65536≤T^[k] (65536+n%65536)

  have easy_descent (n:ℕ) (hn:1 < n) (he:n<65536∨¬Hard n) : ∃ k,T^[k] n<n := by
    by_cases hs:n<65536
    · exact hsmall n hs hn
    · have hHard:=he.resolve_left hs
      dsimp [Hard] at hHard
      push_neg at hHard
      obtain ⟨k,hk,hlt⟩:=hHard
      exact ⟨k,residue_descent 16 n k hk (by norm_num;omega) (by simpa using hlt)⟩

  have bounded_cycle_min (n B:ℕ) (hb:∀ k,T^[k] n≤B) :
      ∃ m i p:ℕ, T^[i] n=m ∧ 0 < p ∧ T^[p] m=m ∧ ∀ k,m ≤ T^[k] m := by
    let f:ℕ→ℕ:=fun k=>T^[k] n
    have hfin:(Set.range f).Finite := (Set.finite_Iic B).subset (by
      rintro z ⟨k,rfl⟩
      exact hb k)
    have hnot : ¬Function.Injective f := fun h=>Set.infinite_range_of_injective h hfin
    obtain ⟨a,b,he,hne⟩:=Function.not_injective_iff.mp hnot
    obtain ⟨i,j,hij,he⟩ : ∃ i j, i < j ∧ f i=f j := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨a,b,h,he⟩
      · exact ⟨b,a,h,he.symm⟩
    let w:=T^[i] n
    let p:=j-i
    have hper : T^[p] w=w := by
      change T^[p] (T^[i] n)=T^[i] n
      rw [←iterate_add_apply,show p+i=j by dsimp [p];omega]
      exact he.symm
    let R:=Set.range (fun k:ℕ=>T^[k] w)
    have hR:R.Nonempty := ⟨w,⟨0,by simp⟩⟩
    obtain ⟨r,hr⟩:=Nat.sInf_mem hR
    let m:=sInf R
    change T^[r] w=m at hr
    refine ⟨m,r+i,p,?_,by dsimp [p];omega,?_,?_⟩
    · rw [iterate_add_apply]
      exact hr
    · rw [←hr,←iterate_add_apply,Nat.add_comm p r,iterate_add_apply,hper]
    · intro k
      apply Nat.sInf_le
      refine ⟨k+r,?_⟩
      change T^[k+r] w=T^[k] m
      rw [iterate_add_apply,hr]

  have hard_bounded_hits
      (hcycle:∀ n:ℕ,65536 ≤ n → n%3≠0 → Hard n → (∀ k,n ≤ T^[k] n) →
        ∀ p:ℕ,0 < p → T^[p] n≠n)
      {n B:ℕ} (hn:0 < n) (hn3:n%3≠0) (hb:∀k,T^[k] n≤B) :
      ∃ k,T^[k] n=1 := by
    obtain ⟨m,i,p,hm,hp,he,hmin⟩:=bounded_cycle_min n B hb
    have hmpos:0 < m := hm ▸ iter_pos hn i
    have hm3:m%3≠0 := hm ▸ iter_mod3 hn3 i
    by_cases hm1:m=1
    · exact ⟨i,hm.trans hm1⟩
    exfalso
    by_cases hEasy:m<65536∨¬Hard m
    · obtain ⟨j,hj⟩:=easy_descent m (by omega) hEasy
      exact (not_lt_of_ge (hmin j)) hj
    · push_neg at hEasy
      exact hcycle m hEasy.1 hm3 hEasy.2 hmin p hp he

  have compressed_convergence
      (hbound:∀ n:ℕ,65536 ≤ n → n%3≠0 → Hard n → ∃ B:ℕ,∀k,T^[k] n≤B)
      (hcycle:∀ n:ℕ,65536 ≤ n → n%3≠0 → Hard n → (∀ k,n ≤ T^[k] n) →
        ∀ p:ℕ,0 < p → T^[p] n≠n) :
      ∀ n:ℕ,0 < n → ∃ k,T^[k] n=1 := by
    have hnon3 : ∀ n:ℕ,0 < n → n%3≠0 → ∃ k,T^[k] n=1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn hn3
        by_cases he:n=1
        · exact ⟨0,by simpa⟩
        by_cases hEasy:n<65536∨¬Hard n
        · obtain ⟨j,hj⟩:=easy_descent n (by omega) hEasy
          obtain ⟨k,hk⟩:=ih _ hj (iter_pos hn j) (iter_mod3 hn3 j)
          exact ⟨k+j,by rw [iterate_add_apply,hk]⟩
        · push_neg at hEasy
          obtain ⟨B,hB⟩:=hbound n hEasy.1 hn3 hEasy.2
          exact hard_bounded_hits hcycle hn hn3 hB
    intro n hn
    obtain ⟨j,hpos,hodd⟩:=oddpart_reaches n hn
    have hmod := T_odd_mod3 hodd
    obtain ⟨k,hk⟩:=hnon3 (T (T^[j] n)) (T_pos hpos) (by omega)
    exact ⟨k+(j+1),by rw [iterate_add_apply,iterate_succ_apply',hk]⟩


  exact compressed_suffices (compressed_convergence hbound hcycle)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257480.main := by
  intro h1 h2
  let T : ℕ→ℕ := fun n => if n%2=0 then n/2 else (3*n+1)/2
  exact compressed_core T (fun _=>rfl) checkedSmall h1 h2

end OMA.R_oeis_a257480_R2
