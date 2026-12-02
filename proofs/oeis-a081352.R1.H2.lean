import OMAReductions.R_oeis_a081352_R1

-- Step oeis-a081352.R1.H2: hypothesis H2 of reduction oeis-a081352.R1
-- Credit: @chenran818

open OMA.S_oeis_a081352

private theorem rat_order {u v s t g h D : ℕ}
    (hv : 0 < v) (ht : 0 < t) (hD : 0 < D) :
    ((u : ℚ) / v + (g : ℚ) / D < (s : ℚ) / t + (h : ℚ) / D) ↔
      u*t*D + g*v*t < s*v*D + h*v*t := by
  have hV : 0 < (v : ℚ) := by exact_mod_cast hv
  have hT : 0 < (t : ℚ) := by exact_mod_cast ht
  have hDD : 0 < (D : ℚ) := by exact_mod_cast hD
  have hM : 0 < (v : ℚ)*t*D := by positivity
  have hl : ((u : ℚ)/v + (g : ℚ)/D)*((v : ℚ)*t*D) =
      (u : ℚ)*t*D + g*v*t := by field_simp <;> ring
  have hr : ((s : ℚ)/t + (h : ℚ)/D)*((v : ℚ)*t*D) =
      (s : ℚ)*v*D + h*v*t := by field_simp <;> ring
  rw [← Rat.mul_lt_mul_right hM, hl, hr]
  norm_cast

private theorem scale_frac (g u v : ℕ) (hg : 0 < g) :
    ((g*u : ℕ) : ℚ)/(g*v : ℕ) = (u : ℚ)/v := by
  push_cast
  exact mul_div_mul_left _ _ (by exact_mod_cast (Nat.ne_of_gt hg))

private theorem threshold_pos (n : ℕ) : 0 < threshold n := by
  unfold threshold
  split <;> omega

private theorem threshold_general {n : ℕ} (hn : 4 ≤ n) :
    (n-3)*n < threshold n := by
  unfold threshold
  split
  · have h1 : n-2 = (n-3)+1 := by omega
    have h2 : n-1 = (n-3)+2 := by omega
    have h3 : n = (n-3)+3 := by omega
    calc
      (n-3)*n = (n-3)*((n-3)+3) := by rw [← h3]
      _ < (n-2)*(n-1)+1 := by rw [h1,h2]; nlinarith
  · rw [Nat.mul_comm n (n-3)]
    omega

private theorem determinant_bound {n g h v t u s D : ℕ}
    (hn : 4 ≤ n) (hD : threshold n ≤ D) (hg : 0 < g) (hh : 0 < h)
    (hv : 2 ≤ v) (ht : 2 ≤ t) (hgv : g*v ≤ n) (hht : h*t ≤ n)
    (hstrict : u*t < s*v) :
    u*t*D + g*v*t < s*v*D + h*v*t := by
  have hDp : 0 < D := lt_of_lt_of_le (threshold_pos n) hD
  have hvn : v ≤ n := le_trans (by calc
      v = 1*v := by simp
      _ ≤ g*v := Nat.mul_le_mul_right v (by omega)) hgv
  have htn : t ≤ n := le_trans (by calc
      t = 1*t := by simp
      _ ≤ h*t := Nat.mul_le_mul_right t (by omega)) hht
  by_cases hgh : g ≤ h
  · exact Nat.add_lt_add_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hstrict hDp)
      (Nat.mul_le_mul_right t (Nat.mul_le_mul_right v hgh))
  · let e := g-h
    let δ := s*v-u*t
    have heq : g = h+e := by dsimp [e]; omega
    have hd : s*v = u*t+δ := by dsimp [δ]; omega
    have hdpos : 1 ≤ δ := by dsimp [δ]; omega
    have hvle : v ≤ h*v := by
      calc
        v = 1*v := by simp
        _ ≤ h*v := Nat.mul_le_mul_right v (by omega)
    have hEV : e*v + v ≤ n := by
      calc
        e*v + v ≤ e*v + h*v := Nat.add_le_add_left hvle _
        _ = g*v := by rw [heq]; ring
        _ ≤ n := hgv
    have hdet : e*v*t < δ*D := by
      have hcommon (hev : e*v ≤ n-3) : e*v*t < δ*D := calc
        e*v*t ≤ (n-3)*n := Nat.mul_le_mul hev htn
        _ < threshold n := threshold_general hn
        _ ≤ D := hD
        _ = 1*D := by simp
        _ ≤ δ*D := Nat.mul_le_mul_right D hdpos
      by_cases hv3 : 3 ≤ v
      · exact hcommon (by omega)
      have hv2 : v = 2 := by omega
      by_cases hp : n%2 = 0
      · have hthr : threshold n = (n-2)*(n-1)+1 := by simp [threshold, hp]
        have hev : e*v ≤ n-2 := by omega
        by_cases ht' : t < n
        · calc
            e*v*t ≤ (n-2)*(n-1) := Nat.mul_le_mul hev (by omega)
            _ < threshold n := by rw [hthr]; omega
            _ ≤ D := hD
            _ = 1*D := by simp
            _ ≤ δ*D := Nat.mul_le_mul_right D hdpos
        · have htn' : t = n := by omega
          have hs2 : 2 ∣ s*v := by rw [hv2, Nat.mul_comm]; exact dvd_mul_right _ _
          have ht2 : 2 ∣ u*t := by
            have hh2 : 2 ∣ t := by rw [htn']; exact Nat.dvd_of_mod_eq_zero hp
            exact dvd_mul_of_dvd_right hh2 _
          have hd2 : 2 ∣ δ := Nat.dvd_sub hs2 ht2
          have hdge : 2 ≤ δ := Nat.le_of_dvd (by omega) hd2
          calc
            e*v*t ≤ (n-2)*n := Nat.mul_le_mul hev htn
            _ ≤ (n-2)*(2*(n-1)) := Nat.mul_le_mul_left _ (by omega)
            _ = 2*((n-2)*(n-1)) := by ring
            _ < 2*D := by rw [hthr] at hD; omega
            _ ≤ δ*D := Nat.mul_le_mul_right _ hdge
      · apply hcommon
        rw [hv2] at hEV ⊢
        omega
    rw [heq, hd]
    simp only [Nat.add_mul]
    omega

private theorem strict_forward {n D a b c d : ℕ}
    (hn : 4 ≤ n) (hD : threshold n ≤ D)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ n)
    (hc : 0 < c) (hcd : c < d) (hd : d ≤ n)
    (hbefore : before a b c d) : f a b D < f c d D := by
  let g := a.gcd b
  let h := c.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hh : 0 < h := Nat.gcd_pos_of_pos_left d hc
  obtain ⟨u, hau⟩ := Nat.gcd_dvd_left a b
  obtain ⟨v, hbv⟩ := Nat.gcd_dvd_right a b
  obtain ⟨s, hcs⟩ := Nat.gcd_dvd_left c d
  obtain ⟨t, hdt⟩ := Nat.gcd_dvd_right c d
  change a = g*u at hau
  change b = g*v at hbv
  change c = h*s at hcs
  change d = h*t at hdt
  have hu : 0 < u := by
    by_contra! hx
    have : u = 0 := by omega
    simp [hau, this] at ha
  have hs : 0 < s := by
    by_contra! hx
    have : s = 0 := by omega
    simp [hcs, this] at hc
  have hv : 2 ≤ v := by
    rw [hau,hbv,Nat.mul_lt_mul_left hg] at hab
    omega
  have ht : 2 ≤ t := by
    rw [hcs,hdt,Nat.mul_lt_mul_left hh] at hcd
    omega
  have hf1 : f a b D = (u : ℚ)/v + (g : ℚ)/D := by
    change (a : ℚ)/b + (g : ℚ)/D = _
    rw [hau,hbv,scale_frac]
    exact hg
  have hf2 : f c d D = (s : ℚ)/t + (h : ℚ)/D := by
    change (c : ℚ)/d + (h : ℚ)/D = _
    rw [hcs,hdt,scale_frac]
    exact hh
  have hDp : 0 < D := lt_of_lt_of_le (threshold_pos n) hD
  rw [hf1,hf2,rat_order (by omega) (by omega) hDp]
  rcases hbefore with hlt | ⟨heq,hac⟩
  · have hnorm : u*t < s*v := by
      rw [hau,hbv,hcs,hdt] at hlt
      have h1 : g*u*(h*t) = (g*h)*(u*t) := by ring
      have h2 : h*s*(g*v) = (g*h)*(s*v) := by ring
      rw [h1,h2,Nat.mul_lt_mul_left (Nat.mul_pos hg hh)] at hlt
      exact hlt
    exact determinant_bound hn hD hg hh hv ht (hbv ▸ hb) (hdt ▸ hd) hnorm
  · have hmult : c*g = a*h := by
      calc
        c*g = (c*a).gcd (c*b) := (Nat.gcd_mul_left c a b).symm
        _ = (a*c).gcd (a*d) := by rw [← heq, Nat.mul_comm c a]
        _ = a*h := Nat.gcd_mul_left a c d
    have hgh : g < h := by
      by_contra! hedge
      have h1 : a*h ≤ a*g := Nat.mul_le_mul_left a hedge
      have h2 : a*g < c*g := Nat.mul_lt_mul_of_pos_right hac hg
      omega
    have hnorm : u*t = s*v := by
      rw [hau,hbv,hcs,hdt] at heq
      apply Nat.mul_left_cancel (Nat.mul_pos hg hh)
      calc
        (g*h)*(u*t) = g*u*(h*t) := by ring
        _ = h*s*(g*v) := heq
        _ = (g*h)*(s*v) := by ring
    rw [hnorm]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right hgh (by omega)) (by omega)) _

private theorem threshold_preserves {n D : ℕ}
    (hn : 4 ≤ n) (hD : threshold n ≤ D) : preserves n D := by
  intro a b c d ha hab hb hc hcd hd
  constructor
  · exact strict_forward hn hD ha hab hb hc hcd hd
  · intro hf
    by_contra! hnot
    by_cases heq : a*d = c*b
    · have hac : c ≤ a := by
        by_contra! h
        exact hnot (Or.inr ⟨heq,h⟩)
      rcases lt_or_eq_of_le hac with hlt | rfl
      · have hh := strict_forward hn hD hc hcd hd ha hab hb
          (Or.inr ⟨heq.symm,hlt⟩)
        exact (not_lt_of_ge (le_of_lt hf)) hh
      · have hbd : d = b := Nat.mul_left_cancel ha heq
        subst d
        exact (lt_irrefl _) hf
    · have hlt : c*b < a*d := by
        have h : ¬ a*d < c*b := fun h => hnot (Or.inl h)
        omega
      have hh := strict_forward hn hD hc hcd hd ha hab hb (Or.inl hlt)
      exact (not_lt_of_ge (le_of_lt hf)) hh

private theorem threshold_lower {n D : ℕ} (hn : 4 ≤ n)
    (hD : 0 < D) (hp : preserves n D) : threshold n ≤ D := by
  let g := n/2
  let t := if n%2=0 then n-1 else n
  let c := (t+1)/2
  have hg : 0 < g := by dsimp [g]; omega
  have hg2 : 2*g ≤ n := by dsimp [g]; omega
  have ht3 : 3 ≤ t := by dsimp [t]; split <;> omega
  have htn : t ≤ n := by dsimp [t]; split <;> omega
  have hto : t%2 = 1 := by dsimp [t]; split <;> omega
  have hc2 : 2*c = t+1 := by dsimp [c]; omega
  have hc : 0 < c := by omega
  have hct : c < t := by omega
  have hgc : (c.gcd t) = 1 := by
    have h1 : c.gcd t ∣ 2*c := dvd_mul_of_dvd_right (Nat.gcd_dvd_left c t) _
    have h2 : c.gcd t ∣ t := Nat.gcd_dvd_right c t
    have h3 : c.gcd t ∣ (2*c-t) := Nat.dvd_sub h1 h2
    rw [show 2*c-t = 1 by omega] at h3
    exact Nat.dvd_one.mp h3
  have hbefore : before g (2*g) c t := Or.inl (by
    calc
      g*t < g*(t+1) := Nat.mul_lt_mul_of_pos_left (by omega) hg
      _ = g*(2*c) := by rw [hc2]
      _ = c*(2*g) := by ring)
  have hpres := (hp g (2*g) c t hg (by omega) hg2 hc hct htn).mp hbefore
  have hfg : f g (2*g) D = (1 : ℚ)/2+(g : ℚ)/D := by
    unfold f
    rw [show g.gcd (2*g) = g by
      exact Nat.gcd_mul_left_right 2 g]
    have he : ((g : ℚ)/(2*g)) = 1/2 := by
      have hG : (g : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg)
      field_simp
    push_cast
    rw [he]
  have hfc : f c t D = (c : ℚ)/t+(1 : ℚ)/D := by unfold f; rw [hgc]; norm_num
  rw [hfg,hfc] at hpres
  have hrat := (rat_order (u:=1) (v:=2) (s:=c) (t:=t) (g:=g) (h:=1) (D:=D)
    (by omega) (by omega) hD).mp (by exact_mod_cast hpres)
  have hexpand : c*2*D = t*D+D := by rw [Nat.mul_comm c 2,hc2,Nat.add_mul]; simp
  rw [hexpand] at hrat
  simp only [Nat.one_mul] at hrat
  have hdiff : 2*(g-1)*t < D := by
    have h1 : g*2*t = 2*(g-1)*t + 2*t := by
      have he : g = (g-1)+1 := by omega
      calc
        g*2*t = ((g-1)+1)*2*t := by rw [← he]
        _ = 2*(g-1)*t+2*t := by ring
    rw [h1] at hrat
    omega
  have hthr : threshold n = 2*(g-1)*t+1 := by
    by_cases hpar : n%2 = 0
    · have he : 2*(g-1) = n-2 := by dsimp [g]; omega
      simp [threshold,t,hpar,he]
    · have he : 2*(g-1) = n-3 := by dsimp [g]; omega
      simp [threshold,t,hpar,he,Nat.mul_comm]
  omega

theorem OMA.solution : OMA.R_oeis_a081352_R1.H2 := by
  intro n hn
  exact ⟨⟨threshold_pos n, threshold_preserves hn (le_refl _)⟩,
    fun D hD => threshold_lower hn hD.1 hD.2⟩
