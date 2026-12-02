import OMAReductions.R_oeis_a074987_R1

-- Reduction oeis-a074987.R1.H2.R2 of step oeis-a074987.R1.H2
-- Credit: @chenran818

namespace OMA.R_oeis_a074987_R1_H2_R2

/-! The Carmichael–Klee–Ford switching lemma (Ford, The Distribution of Totients, Lemma 7.2 and §7.3) gives the closure rules. Here every switch is proved to give a distinct partner at most 2*n, not merely an unbounded partner. The remaining problems concern finite sets of primes, not totients. We credit @loopstudioapp and @dogaozden for the preceding reductions. -/

open scoped BigOperators
private lemma totient_scale {a b : ℕ} (ha : 0<a) (h : a ∣ b) :
    (a*b).totient = a*b.totient := by
  have he := Nat.totient_gcd_mul_totient_mul a b
  rw [Nat.gcd_eq_left h] at he
  have hp := Nat.totient_pos.mpr ha
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    a.totient * (a*b).totient = a.totient*b.totient*a := he
    _ = a.totient*(a*b.totient) := by ring

private lemma no_partner_forces_square (n d e c q : ℕ) (hn : 0 < n)
    (hno : ∀ m, m ≠ n → m ≤ 2*n → m.totient ≠ n.totient)
    (hfac : n = d*e*c) (hcop : d.Coprime (e*c))
    (hscale : (e*c).totient = e*c.totient)
    (hq : q.Prime) (he : q=e*d.totient+1) (hdv : q-1 ∣ n) : q^2 ∣ n := by
  by_contra hs
  by_cases hqdiv : q ∣ n
  · obtain ⟨b,hb⟩ := hqdiv
    have hbp : 0 < b := by
      by_contra! h
      have hb0 : b=0 := by omega
      simp [hb0] at hb
      omega
    have hqnb : ¬q ∣ b := by
      intro h
      apply hs
      rw [hb,pow_two]
      exact Nat.mul_dvd_mul_left q h
    have hqcop : (q-1).Coprime q := by
      rw [Nat.coprime_comm, Nat.coprime_self_sub_right hq.one_lt.le]
      exact Nat.coprime_one_right _
    have hdb : q-1 ∣ b := hqcop.dvd_of_dvd_mul_left (hb ▸ hdv)
    have hp : 0 < q-1 := by have := hq.two_le; omega
    have hlt : (q-1)*b < n := by
      rw [hb]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hbp
    apply hno ((q-1)*b) hlt.ne (by omega)
    rw [hb, Nat.totient_mul_of_prime_of_not_dvd hq hqnb, totient_scale hp hdb]
  · have hqnc : ¬q ∣ c := by
      intro h
      exact hqdiv (hfac ▸ (dvd_mul_of_dvd_right h (d*e)))
    have hlt : (q*c) ≠ n := by
      intro h
      exact hqdiv (h ▸ dvd_mul_right q c)
    have hde : 0 < d*e := by
      by_contra! h; have : d*e=0 := by omega
      simp [this] at hfac; omega
    have h1 : e*d.totient ≤ d*e := by
      rw [mul_comm d e]
      exact Nat.mul_le_mul_left e (Nat.totient_le d)
    have h2 : q ≤ 2*(d*e) := by omega
    have h3 : q*c ≤ 2*n := by
      rw [hfac, ←mul_assoc]
      exact Nat.mul_le_mul_right c h2
    apply hno (q*c) hlt h3
    rw [Nat.totient_mul_of_prime_of_not_dvd hq hqnc, hfac, mul_assoc,
      Nat.totient_mul hcop, hscale]
    rw [he, Nat.add_sub_cancel]
    ring

private lemma prod_data {n : ℕ} (K : Finset ℕ)
    (h : ∀ p ∈ K, p.Prime ∧ 5 ≤ p ∧ p^2 ∣ n) :
    (∏ p ∈ K, p)^2 ∣ n ∧ (∏ p ∈ K, p).Coprime 6 ∧ 0 < ∏ p ∈ K, p := by
  refine ⟨?_,?_,?_⟩
  · rw [←Finset.prod_pow]
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        (((Nat.coprime_primes (h p hp).1 (h q hq).1).mpr hpq).pow_left 2 |>.pow_right 2)
    · exact fun p hp => (h p hp).2.2
  · apply Nat.Coprime.prod_left
    intro p hp
    have hp' := h p hp
    have h2 : p.Coprime 2 := (Nat.coprime_primes hp'.1 Nat.prime_two).mpr (by omega)
    have h3 : p.Coprime 3 := (Nat.coprime_primes hp'.1 Nat.prime_three).mpr (by omega)
    exact h2.mul_right h3
  · exact Finset.prod_pos (fun p hp => (h p hp).1.pos)

private lemma base_closure (n K : ℕ) (hn : 0<n)
    (hno : ∀ m, m ≠ n → m ≤ 2*n → m.totient ≠ n.totient)
    (h36 : 36 ∣ n) (hk : K^2 ∣ n) (hcop : K.Coprime 6)
    (hK : 0<K) (hp : (6*K+1).Prime) : (6*K+1)^2 ∣ n := by
  have hc : (36:ℕ).Coprime (K^2) := by
    have := (hcop.symm.pow_left 2).pow_right 2
    exact this
  have hdiv := hc.mul_dvd_of_dvd_of_dvd h36 hk
  have hd : (6*K)^2 ∣ n := by simpa [mul_pow] using hdiv
  obtain ⟨b,hb⟩ := hd
  have hfac : n=1*(6*K)*((6*K)*b) := by rw [hb]; ring
  apply no_partner_forces_square n 1 (6*K) ((6*K)*b) (6*K+1) hn hno hfac
  · simp
  · apply totient_scale (by positivity)
    exact dvd_mul_right _ _
  · exact hp
  · simp
  · rw [Nat.add_sub_cancel, hfac]
    exact dvd_mul_of_dvd_left (by simp) _

private lemma case_I_closure (n K : ℕ) (hn : 0<n)
    (hno : ∀ m, m ≠ n → m ≤ 2*n → m.totient ≠ n.totient)
    (h36 : 36 ∣ n) (hnot27 : ¬27 ∣ n) (hk : K^2 ∣ n) (hcop : K.Coprime 6)
    (hK : 0<K) (hp : (12*K+1).Prime) : (12*K+1)^2 ∣ n := by
  have hc : (36:ℕ).Coprime (K^2) := (hcop.symm.pow_left 2).pow_right 2
  have hdiv := hc.mul_dvd_of_dvd_of_dvd h36 hk
  obtain ⟨b,hb⟩ := hdiv
  have hfac : n=9*(2*K)*((2*K)*b) := by rw [hb]; ring
  have hcop9 : (9:ℕ).Coprime ((2*K)*((2*K)*b)) := by
    change (3^2:ℕ).Coprime _
    apply Nat.Coprime.pow_left 2
    apply (Nat.prime_three.coprime_iff_not_dvd).mpr
    intro h
    apply hnot27
    rw [hfac, mul_assoc, show (27:ℕ)=9*3 by decide]
    exact Nat.mul_dvd_mul_left 9 h
  apply no_partner_forces_square n 9 (2*K) ((2*K)*b) (12*K+1) hn hno hfac hcop9
  · apply totient_scale (by positivity)
    exact dvd_mul_right _ _
  · exact hp
  · rw [show Nat.totient 9=6 by decide]
    ring
  · rw [Nat.add_sub_cancel,hb]
    exact ⟨3*K*b, by ring⟩

private lemma case_II_closure (n K : ℕ) (hn : 0<n)
    (hno : ∀ m, m ≠ n → m ≤ 2*n → m.totient ≠ n.totient)
    (h108 : 108 ∣ n) (hk : K^2 ∣ n) (hcop : K.Coprime 6)
    (hK : 0<K) (hp : (18*K+1).Prime) : (18*K+1)^2 ∣ n := by
  have h108cop : (108:ℕ).Coprime (K^2) := by
    have := (hcop.symm.pow_left 3).pow_right 2
    exact Nat.Coprime.coprime_dvd_left (by decide : (108:ℕ) ∣ 6^3) this
  have hdiv := h108cop.mul_dvd_of_dvd_of_dvd h108 hk
  obtain ⟨b,hb⟩ := hdiv
  have hfac : n=1*(18*K)*((6*K)*b) := by rw [hb]; ring
  have hscale : ((18*K)*((6*K)*b)).totient=(18*K)*((6*K)*b).totient := by
    rw [show (18*K)*((6*K)*b)=3*((6*K)*((6*K)*b)) by ring,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_three (by
        exact ⟨2*K*((6*K)*b), by ring⟩),
      totient_scale (by positivity : 0<6*K) (dvd_mul_right (6*K) b)]
    ring
  apply no_partner_forces_square n 1 (18*K) ((6*K)*b) (18*K+1) hn hno hfac (by simp) hscale hp
  · simp
  · rw [Nat.add_sub_cancel,hfac]
    exact dvd_mul_of_dvd_left (by simp) _

-- No finite prime set closed under the 6 and 12 product rules (exact 3-adic valuation 2).
def H1 : Prop := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 5 ≤ p) →
  7 ∈ S → 43 ∈ S →
  (∀ K ⊆ S, (6*(∏ p ∈ K,p)+1).Prime → 6*(∏ p ∈ K,p)+1 ∈ S) →
  (∀ K ⊆ S, (12*(∏ p ∈ K,p)+1).Prime → 12*(∏ p ∈ K,p)+1 ∈ S) → False

-- No finite prime set closed under the 6 and 18 product rules (3-adic valuation ≥3).
def H2 : Prop := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 5 ≤ p) →
  7 ∈ S → 43 ∈ S →
  (∀ K ⊆ S, (6*(∏ p ∈ K,p)+1).Prime → 6*(∏ p ∈ K,p)+1 ∈ S) →
  (∀ K ⊆ S, (18*(∏ p ∈ K,p)+1).Prime → 18*(∏ p ∈ K,p)+1 ∈ S) → False

theorem main : H1 → H2 → OMA.R_oeis_a074987_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a074987_R1.H2
  intro n hn hd h8
  by_contra! hno
  have h36 : 36 ∣ n := dvd_trans (by norm_num : 36 ∣ 1806^2) hd
  let S := n.primeFactors.filter (fun p => 5 ≤ p ∧ p^2 ∣ n)
  have hS : ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ 5 ≤ p ∧ p^2 ∣ n := by
    intro p
    simp only [S, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp,hd,hne⟩,h5,hs⟩
      exact ⟨hp,h5,hs⟩
    · rintro ⟨hp,h5,hs⟩
      exact ⟨⟨hp,(dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans hs,hn.ne'⟩,h5,hs⟩
  have h7 : 7 ∈ S := (hS 7).mpr ⟨by decide,by decide,dvd_trans (by norm_num : 7^2 ∣ 1806^2) hd⟩
  have h43 : 43 ∈ S := (hS 43).mpr ⟨by decide,by decide,dvd_trans (by norm_num : 43^2 ∣ 1806^2) hd⟩
  have hprime : ∀ p ∈ S, p.Prime ∧ 5≤p := fun p hp => ⟨((hS p).mp hp).1,((hS p).mp hp).2.1⟩
  have hbase : ∀ K ⊆ S, (6*(∏ p ∈ K,p)+1).Prime → 6*(∏ p ∈ K,p)+1 ∈ S := by
    intro K hK hp
    obtain ⟨hdv,hcop,hpos⟩ := prod_data K (fun p hp => (hS p).mp (hK hp))
    exact (hS _).mpr ⟨hp,(le_trans (by decide : 5≤6*1+1) (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hpos) 1)),base_closure n _ hn hno h36 hdv hcop hpos hp⟩
  unfold H1 at h1
  unfold H2 at h2
  by_cases h27 : 27 ∣ n
  · refine h2 S hprime h7 h43 hbase ?_
    intro K hK hp
    obtain ⟨hdv,hcop,hpos⟩ := prod_data K (fun p hp => (hS p).mp (hK hp))
    have h4 : 4 ∣ n := dvd_trans (by norm_num : 4 ∣ 36) h36
    have h108 : 108 ∣ n := by
      change 4 * 27 ∣ n
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 27) h4 h27
    exact (hS _).mpr ⟨hp,(le_trans (by decide : 5≤18*1+1) (Nat.add_le_add_right (Nat.mul_le_mul_left 18 hpos) 1)),case_II_closure n _ hn hno h108 hdv hcop hpos hp⟩
  · refine h1 S hprime h7 h43 hbase ?_
    intro K hK hp
    obtain ⟨hdv,hcop,hpos⟩ := prod_data K (fun p hp => (hS p).mp (hK hp))
    exact (hS _).mpr ⟨hp,(le_trans (by decide : 5≤12*1+1) (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hpos) 1)),case_I_closure n _ hn hno h36 h27 hdv hcop hpos hp⟩


end OMA.R_oeis_a074987_R1_H2_R2
