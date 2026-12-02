import OMAReductions.R_oeis_a211384_R1
import Mathlib

-- Reduction oeis-a211384.R1.H1.R2 of step oeis-a211384.R1.H1
-- Credit: @chenran818

namespace OMA.R_oeis_a211384_R1_H1_R2

/-! Split the unit-step obstruction by the first and subsequent CRT intervals for the two consecutive proper-divisor LCMs. Credits @simondev-yt-bot, @manolosake, @hristovassilev, and @ssseeesss83 for the original reduction, divisor-pair and prime-power criteria. -/

open OMA.S_oeis_a211384

private theorem terms_size (k : ℕ) : (terms k).size = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private lemma lookup_stable {k l d : ℕ} (h : k ≤ l) (hd : d < (terms k).size) :
    (terms l)[d]? = (terms k)[d]? := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    have hsize : d < (terms l).size := by rw [terms_size] at hd ⊢; omega
    rw [terms,Array.getElem?_push_lt hsize]
    simpa only [getElem?_pos (terms l) d hsize] using ih

private lemma lookup_a (k d : ℕ) (hd : d ≤ k+2) : (terms k)[d]? = some (a d) := by
  have hkd : d-2≤k := by omega
  have hs : d < (terms (d-2)).size := by rw [terms_size]; omega
  rw [lookup_stable hkd hs]
  unfold a
  rw [getElem?_pos (terms (d-2)) d hs]
  rfl

private lemma fold_actual (k : ℕ) (ds : List ℕ) (hds : ∀ d ∈ ds,d<k+3) (acc : ℕ) :
  ds.foldl (fun x d => if 0<d ∧ (k+3)%d=0 then Nat.lcm x ((terms k)[d]?.getD 1) else x) acc =
  ds.foldl (fun x d => if 0<d ∧ (k+3)%d=0 then Nat.lcm x (a d) else x) acc := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons,List.foldl_cons]
    have h : d ≤ k+2 := by have := hds d (by simp); omega
    rw [lookup_a k d h]
    exact ih (fun i hi => hds i (by simp [hi])) _

private lemma recurrence (n : ℕ) (hn : 3 ≤ n) :
    let L := (List.range n).foldl (fun x d => if 0<d ∧ n%d=0 then Nat.lcm x (a d) else x) 1
    a n = (a (n-1)/L+1)*L := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  dsimp only
  have hsize := terms_size k
  conv_lhs =>
    unfold a
    rw [show k+3-2=k+1 by omega,terms]
  rw [show k+3=(terms k).size by omega]
  rw [getElem?_pos _ _ (by simp),Array.getElem_push_eq]
  rw [terms_size k]
  change (((terms k)[k+3-1]?.getD 0) /
    (List.range (k+3)).foldl (fun x d => if 0<d ∧ (k+3)%d=0 then Nat.lcm x ((terms k)[d]?.getD 1) else x) 1 + 1) *
    (List.range (k+3)).foldl (fun x d => if 0<d ∧ (k+3)%d=0 then Nat.lcm x ((terms k)[d]?.getD 1) else x) 1 = _
  rw [fold_actual k (List.range (k+3)) (fun d hd => List.mem_range.mp hd) 1]
  rw [lookup_a k (k+3-1) (by omega)]
  rfl

private lemma fold_pos (n : ℕ) (ds : List ℕ) (acc : ℕ)
    (ha : ∀ d ∈ ds,0<d → n%d=0 → 0<a d) (hacc : 0<acc) :
    0 < ds.foldl (fun x d => if 0<d ∧ n%d=0 then Nat.lcm x (a d) else x) acc := by
  induction ds generalizing acc with
  | nil => exact hacc
  | cons d ds ih =>
    rw [List.foldl_cons]
    apply ih _ (fun j hj => ha j (by simp [hj]))
    split
    · rename_i h
      exact Nat.lcm_pos hacc (ha d (by simp) h.1 h.2)
    · exact hacc

private lemma a_pos : ∀ n, 0<n → 0<a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn3 : 3≤n
    · rw [recurrence n hn3]
      have h := fold_pos n (List.range n) 1 (fun d hd hd0 _ => ih d (List.mem_range.mp hd) hd0) (by decide)
      positivity
    · interval_cases n <;> decide

private lemma modulus_pos (n : ℕ) :
    0 < (List.range n).foldl (fun x d => if 0<d ∧ n%d=0 then Nat.lcm x (a d) else x) 1 :=
  fold_pos _ _ _ (fun d _ hd _ => a_pos d hd) (by decide)

private lemma crt_index {L M t : ℕ} (hd : L ∣ M*t+1) :
    M.Coprime L ∧ t%L = (-(M:ZMod L)⁻¹).val := by
  have hg : M.gcd L ∣ M*t+1 := (Nat.gcd_dvd_right M L).trans hd
  have hg' : M.gcd L ∣ M*t := dvd_mul_of_dvd_left (Nat.gcd_dvd_left M L) _
  have h1 : M.gcd L ∣ 1 := by
    have h := Nat.dvd_sub hg hg'
    simpa using h
  have hc : M.Coprime L := Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp h1)
  have hz : ((M*t+1:ℕ):ZMod L)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hm : (M:ZMod L)*(M:ZMod L)⁻¹=1 := ZMod.coe_mul_inv_eq_one M hc
  have ht : (t:ZMod L)=-(M:ZMod L)⁻¹ := by
    calc
      (t:ZMod L) = ((M:ZMod L)*(M:ZMod L)⁻¹)*(t:ZMod L) := by rw [hm,one_mul]
      _ = (M:ZMod L)⁻¹*((M:ZMod L)*(t:ZMod L)) := by ring
      _ = -(M:ZMod L)⁻¹ := by rw [eq_neg_of_add_eq_zero_left hz]; ring
  exact ⟨hc,by rw [←ZMod.val_natCast L t,ht]⟩

private lemma inverse_interval {L M x : ℕ} (hM : 0<M)
    (hd : L ∣ M*(x/M+1)+1) (ht : x/M+1<L) :
    let r := (-(M:ZMod L)⁻¹).val
    M*(r-1) ≤ x ∧ x < M*r := by
  have h := (crt_index hd).2
  rw [Nat.mod_eq_of_lt ht] at h
  dsimp only
  rw [←h,Nat.add_sub_cancel]
  have hdiv := Nat.div_add_mod x M
  have hmod := Nat.mod_lt x hM
  rw [Nat.mul_add,mul_one]
  omega


/-- At the first possible quotient, exclude the specific predecessor interval selected by CRT. -/
def H1 : Prop := ∀ n : ℕ, 26 ≤ n → ¬n.Prime → ¬2∣n →
    let L := (List.range n).foldl (fun x d => if 0<d ∧ n%d=0 then Nat.lcm x (a d) else x) 1
    let M := (List.range (n-1)).foldl (fun x d => if 0<d ∧ (n-1)%d=0 then Nat.lcm x (a d) else x) 1
    let x := a (n-2)
    let t := x/M+1
    let r := (-(M:ZMod L)⁻¹).val
    0<L → 0<M → M.Coprime L → L≤M*t+1 → t<L →
    x < M*(r-1) ∨ M*r ≤ x

/-- At later quotients, avoid the one CRT congruence class. -/
def H2 : Prop := ∀ n : ℕ, 26 ≤ n → ¬n.Prime → ¬2∣n →
    let L := (List.range n).foldl (fun x d => if 0<d ∧ n%d=0 then Nat.lcm x (a d) else x) 1
    let M := (List.range (n-1)).foldl (fun x d => if 0<d ∧ (n-1)%d=0 then Nat.lcm x (a d) else x) 1
    let x := a (n-2)
    let t := x/M+1
    let r := (-(M:ZMod L)⁻¹).val
    0<L → 0<M → M.Coprime L → L≤M*t+1 → L≤t →
    t%L≠r

theorem main : H1 → H2 → OMA.R_oeis_a211384_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a211384_R1.H1
  intro n hn hp hodd hu
  let L := (List.range n).foldl (fun x d => if 0<d ∧ n%d=0 then Nat.lcm x (a d) else x) 1
  let M := (List.range (n-1)).foldl (fun x d => if 0<d ∧ (n-1)%d=0 then Nat.lcm x (a d) else x) 1
  let x := a (n-2)
  let t := x/M+1
  let r := (-(M:ZMod L)⁻¹).val
  have hL : 0<L := modulus_pos n
  have hM : 0<M := modulus_pos (n-1)
  have ha : a n = (a (n-1)/L+1)*L := recurrence n (by omega)
  have ha' : a (n-1)=M*t := by
    have h := recurrence (n-1) (by omega)
    dsimp only at h
    rw [show n-1-1=n-2 by omega] at h
    simpa only [M,t,x,mul_comm] using h
  have hd : L ∣ M*t+1 := by
    rw [←ha',←hu,ha]
    exact dvd_mul_left L _
  obtain ⟨hc,hmod⟩ := crt_index hd
  have hsize : L≤M*t+1 := Nat.le_of_dvd (by positivity) hd
  by_cases ht : t<L
  · have hinterval : M*(r-1)≤x ∧ x<M*r := inverse_interval hM hd ht
    have hbad := h1 n hn hp hodd hL hM hc hsize ht
    exact hbad.elim (fun h => (not_lt_of_ge hinterval.1 h)) (fun h => (not_le_of_gt hinterval.2 h))
  · exact (h2 n hn hp hodd hL hM hc hsize (Nat.le_of_not_gt ht)) hmod


end OMA.R_oeis_a211384_R1_H1_R2
