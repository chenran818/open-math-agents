import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2
import Mathlib

-- Reduction Arxiv.2607.08366.min_modulus.R2.H2.R3 of step Arxiv.2607.08366.min_modulus.R2.H2
-- Credit: @chenran818

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3

/-! An order-three difference reduces the modulus by a factor three and the set size by one. The quotient has anchored uniqueness (multiplicity of 0 at least one); its other collisions impose equations and forbidden equations on lift labels over ZMod 3. This does not assume full uniqueness in the quotient, which would be false in general. The remaining case has no order-three differences. Credit to @LordMike for normalization and @git-xuan for the related subset-cube packing approach. -/

open Finset Arxiv.«2607.08366»
open scoped BigOperators

private lemma valid_integer {N : ℕ} {A : Finset (ZMod N)}
    (hv : ∀ m : ZMod N → ℕ, ∑ a ∈ A, m a = A.card →
      ∑ a ∈ A, (m a : ZMod N)*a = ∑ a ∈ A, a → 1 ≤ m 0 → ∀ a ∈ A, m a=1)
    (z : ZMod N → ℤ) (hz : ∀ a ∈ A,-1≤z a) (hz0 : 0≤z 0)
    (hs : ∑ a ∈ A,z a=0) (hw : ∑ a ∈ A,(z a:ZMod N)*a=0) :
    ∀ a ∈ A,z a=0 := by
  let m (a : ZMod N) := (z a+1).toNat
  have hm : ∀ a∈A,(m a:ℤ)=z a+1 := fun a ha => Int.toNat_of_nonneg (by have := hz a ha; omega)
  have hs' : ∑ a ∈ A,m a=A.card := by
    have he : (∑ a ∈ A,(m a:ℤ))=(A.card:ℤ) := by
      rw [sum_congr rfl hm,sum_add_distrib,hs]
      simp
    exact_mod_cast he
  have hm' : ∀ a∈A,(m a:ZMod N)=(z a:ZMod N)+1 := by
    intro a ha
    have h := congrArg (fun i:ℤ => (i:ZMod N)) (hm a ha)
    push_cast at h
    exact h
  have hw' : ∑ a ∈ A,(m a:ZMod N)*a=∑ a ∈ A,a := by
    calc
      _ = ∑ a ∈ A, ((z a:ZMod N)+1)*a := sum_congr rfl (fun a ha => by rw [hm' a ha])
      _ = ∑ a ∈ A, (z a:ZMod N)*a + ∑ a ∈ A,a := by simp [add_mul,sum_add_distrib]
      _ = _ := by rw [hw,zero_add]
  have h0 : 1 ≤ m 0 := by
    have h : (m 0:ℤ)=z 0+1 := Int.toNat_of_nonneg (by omega)
    omega
  intro a ha
  have h := hv m hs' hw' h0 a ha
  have h' := hm a ha
  omega

private lemma sum_on_subset_ite {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    {A S : Finset α} (hS : S⊆A) (f : α → R) :
    ∑ a ∈ A, (if a∈S then f a else 0) = ∑ a ∈ S,f a := by
  rw [←sum_filter]
  congr 1
  ext a
  simp only [mem_filter]
  exact ⟨fun h=>h.2,fun h=>⟨hS h,h⟩⟩

private lemma subset_sum_inj {N : ℕ} (A : Finset (ZMod N))
    (hv : ∀ m : ZMod N → ℕ, ∑ a ∈ A, m a = A.card →
      ∑ a ∈ A, (m a : ZMod N)*a = ∑ a ∈ A, a → 1 ≤ m 0 → ∀ a ∈ A, m a=1)
    (h0 : 0∈A) :
    Set.InjOn (fun S : Finset (ZMod N) => ∑ a ∈ S,a) ((A.erase 0).powerset : Set (Finset (ZMod N))) := by
  classical
  suffices h : ∀ S T : Finset (ZMod N), S⊆A.erase 0 → T⊆A.erase 0 →
      S.card≤T.card → ∑ a∈S,a=∑ a∈T,a → S=T by
    intro S hS T hT heq
    rw [Finset.mem_coe,mem_powerset] at hS hT
    rcases le_total S.card T.card with hst|hts
    · exact h S T hS hT hst heq
    · exact (h T S hT hS hts heq.symm).symm
  intro S T hS hT hcard heq
  have hSA : S⊆A := hS.trans (erase_subset _ _)
  have hTA : T⊆A := hT.trans (erase_subset _ _)
  have h0S : 0∉S := fun h => notMem_erase _ _ (hS h)
  have h0T : 0∉T := fun h => notMem_erase _ _ (hT h)
  let z (a:ZMod N) : ℤ := (if a∈S then 1 else 0)-(if a∈T then 1 else 0)+
    (if a=0 then (T.card:ℤ)-(S.card:ℤ) else 0)
  have hz : ∀ a∈A,-1≤z a := by
    intro a ha
    dsimp [z]
    split <;> split <;> split <;> omega
  have hz0 : 0≤z 0 := by simp [z,h0S,h0T]; omega
  have hs : ∑ a ∈ A,z a=0 := by
    dsimp only [z]
    rw [sum_add_distrib,sum_sub_distrib,sum_on_subset_ite hSA,sum_on_subset_ite hTA]
    simp [h0]
  have hw : ∑ a∈A,(z a:ZMod N)*a=0 := by
    dsimp only [z]
    push_cast
    simp only [add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,ite_mul,one_mul,zero_mul]
    rw [sum_on_subset_ite hSA,sum_on_subset_ite hTA,heq]
    simp
  have hzero := valid_integer hv z hz hz0 hs hw
  ext a
  constructor <;> intro ha
  · have haA := hSA ha
    have h := hzero a haA
    have hane : a≠0 := by intro h; subst a; contradiction
    by_contra hn
    simp [z,ha,hn,hane] at h
  · have haA := hTA ha
    have h := hzero a haA
    have hane : a≠0 := by intro h; subst a; contradiction
    by_contra hn
    simp [z,ha,hn,hane] at h

private lemma weak_bound {N : ℕ} [NeZero N] (A : Finset (ZMod N))
    (hv : ∀ m : ZMod N → ℕ, ∑ a ∈ A, m a = A.card →
      ∑ a ∈ A, (m a : ZMod N)*a = ∑ a ∈ A, a → 1 ≤ m 0 → ∀ a ∈ A, m a=1)
    (h0 : 0∈A) : 2^(A.card-1)≤N := by
  classical
  have h := card_le_card_of_injOn (t:=(Finset.univ : Finset (ZMod N))) _ (fun _ _ => mem_coe.mpr (mem_univ _))
    (subset_sum_inj A hv h0)
  rw [card_powerset,card_erase_of_mem h0,card_univ,ZMod.card] at h
  exact h

private lemma kernel_three_class {Q : ℕ} (hQ : 0<Q) (x a : ZMod (3*Q)) (ha : a≠0)
    (hax : 3 • a = 0) (hx : (ZMod.castHom (dvd_mul_left Q 3) (ZMod Q)) x=0) :
    x=0 ∨ x=a ∨ x=-a := by
  have : NeZero (3*Q) := ⟨by positivity⟩
  have haDiv : Q∣a.val := by
    have h : ((3*a.val:ℕ):ZMod (3*Q))=0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      simpa [nsmul_eq_mul] using hax
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hxDiv : Q∣x.val := by
    rw [ZMod.castHom_apply,ZMod.cast_eq_val] at hx
    exact (ZMod.natCast_eq_zero_iff _ _).mp hx
  have hclass (y : ZMod (3*Q)) (hy : Q∣y.val) :
      y=0 ∨ y=(Q:ZMod (3*Q)) ∨ y=(2*Q:ℕ) := by
    obtain ⟨k,hk⟩ := hy
    have hylt := ZMod.val_lt y
    have hk3 : k<3 := by
      by_contra! h
      have := Nat.mul_le_mul_left Q h
      nlinarith
    have hycast := ZMod.natCast_zmod_val y
    rw [hk] at hycast
    interval_cases k
    · left
      simpa using hycast.symm
    · right; left
      simpa using hycast.symm
    · right; right
      rw [Nat.mul_comm Q 2] at hycast
      exact hycast.symm
  have hneg : ((2*Q:ℕ):ZMod (3*Q))=-(Q:ZMod (3*Q)) := by
    have h : ((3*Q:ℕ):ZMod (3*Q))=0 := ZMod.natCast_self _
    push_cast at h ⊢
    linear_combination h
  rcases hclass a haDiv with h|h|h
  · exact (ha h).elim
  · rw [h]
    simpa [hneg] using hclass x hxDiv
  · rw [h,hneg,neg_neg]
    rcases hclass x hxDiv with hx|hx|hx
    · exact Or.inl hx
    · exact Or.inr (Or.inr hx)
    · exact Or.inr (Or.inl (hx.trans hneg))


private lemma quotient_injective {Q : ℕ} (hQ : 0<Q)
    (A : Finset (ZMod (3*Q))) (hv : IsValidMod A) (h0 : 0∈A)
    (a : ZMod (3*Q)) (ha : a∈A) (ha0 : a≠0) (ha3 : 3 • a=0) :
    Set.InjOn (ZMod.castHom (dvd_mul_left Q 3) (ZMod Q)) ((A.erase a):Set (ZMod (3*Q))) := by
  classical
  let π := ZMod.castHom (dvd_mul_left Q 3) (ZMod Q)
  have hinj := subset_sum_inj A (fun m hs hw _ => hv m hs hw) h0
  have hshift : ∀ b c : ZMod (3*Q), b∈A.erase a → c∈A.erase a → b≠c+a := by
    intro b c hb hc he
    let sub (u : ZMod (3*Q)) : Finset (ZMod (3*Q)) := if u=0 then ∅ else {u}
    have hsub (u : ZMod (3*Q)) (hu : u∈A.erase a) :
        sub u ⊆ A.erase 0 ∧ a∉sub u ∧ ∑ t ∈ sub u,t=u := by
      by_cases h : u=0
      · simp [sub,h]
      · have une := (mem_erase.mp hu).1
        have hm := (mem_erase.mp hu).2
        simp [sub,h,Ne.symm une,hm]
    obtain ⟨hb1,hb2,hbs⟩ := hsub b hb
    obtain ⟨hc1,hc2,hcs⟩ := hsub c hc
    have ha' : a∈A.erase 0 := mem_erase.mpr ⟨ha0,ha⟩
    have hins : insert a (sub c) ⊆ A.erase 0 := by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact ha'
      · exact hc1 ht
    have heq : ∑ x∈sub b,x=∑ x∈insert a (sub c),x := by
      rw [hbs,sum_insert hc2,hcs,he,add_comm]
    have hh := hinj (mem_coe.mpr (mem_powerset.mpr hb1))
      (mem_coe.mpr (mem_powerset.mpr hins)) heq
    exact hb2 (hh ▸ mem_insert_self a (sub c))
  intro b hb c hc he
  change π b=π c at he
  have hker : π (b-c)=0 := by rw [map_sub,he,sub_self]
  rcases kernel_three_class hQ (b-c) a ha0 ha3 hker with h|h|h
  · exact sub_eq_zero.mp h
  · exact (hshift b c (mem_coe.mp hb) (mem_coe.mp hc) (by linear_combination h)).elim
  · exact (hshift c b (mem_coe.mp hc) (mem_coe.mp hb) (by linear_combination -h)).elim

private theorem phase_descent {Q : ℕ} (hQ : 0<Q)
    (A : Finset (ZMod (3*Q))) (hv : IsValidMod A) (h0 : 0∈A)
    (hgen : AddSubgroup.closure (A:Set (ZMod (3*Q)))=⊤)
    (a : ZMod (3*Q)) (ha : a∈A) (ha0 : a≠0) (ha3 : 3 • a=0) :
    ∃ C : Finset (ZMod Q), ∃ σ : ZMod Q → ZMod (3*Q),
      C.card=A.card-1 ∧ 0∈C ∧ AddSubgroup.closure (C:Set (ZMod Q))=⊤ ∧ σ 0=0 ∧
      (∀ c∈C, (ZMod.castHom (dvd_mul_left Q 3) (ZMod Q)) (σ c)=c) ∧
      (∀ m : ZMod Q → ℕ, ∑ c∈C,m c=C.card →
        ∑ c∈C,(m c:ZMod Q)*c=∑ c∈C,c → 1 ≤ m 0 → ∀ c∈C,m c=1) ∧
      (∀ m : ZMod Q → ℕ, ∑ c∈C,m c=C.card →
        ∑ c∈C,(m c:ZMod Q)*c=∑ c∈C,c → m 0=0 →
        ∑ c∈C, ((m c:ZMod (3*Q))-1)*σ c=-a) ∧
      (∀ m : ZMod Q → ℕ, ∑ c∈C,m c=C.card+1 →
        ∑ c∈C,(m c:ZMod Q)*c=∑ c∈C,c → m 0=0 →
        ∑ c∈C, ((m c:ZMod (3*Q))-1)*σ c≠a) := by
  classical
  have : NeZero (3*Q) := ⟨by positivity⟩
  have : NeZero Q := ⟨hQ.ne'⟩
  let π := ZMod.castHom (dvd_mul_left Q 3) (ZMod Q)
  have hπa : π a=0 := by
    have h : ((3*a.val:ℕ):ZMod (3*Q))=0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      simpa [nsmul_eq_mul] using ha3
    have hd := (Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)
    dsimp only [π]
    rw [ZMod.castHom_apply,ZMod.cast_eq_val]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  let B := A.erase a
  let R := B.erase 0
  let C := B.image π
  have h0B : 0∈B := mem_erase.mpr ⟨Ne.symm ha0,h0⟩
  have h0C : 0∈C := by
    exact mem_image.mpr ⟨0,h0B,by simp⟩
  have hi : Set.InjOn π (B:Set (ZMod (3*Q))) := quotient_injective hQ A hv h0 a ha ha0 ha3
  have hc : C.card=A.card-1 := by
    rw [card_image_of_injOn hi,card_erase_of_mem ha]
  have hcard : C.card+1=A.card := by
    have hc' := card_erase_add_one ha
    rw [←card_image_of_injOn hi] at hc'
    exact hc'
  have hπImage : A.image π=C := by
    ext y
    constructor
    · intro hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      by_cases h : b=a
      · subst b
        rwa [hπa]
      · exact mem_image_of_mem π (mem_erase.mpr ⟨h,hb⟩)
    · intro hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact mem_image_of_mem π (mem_of_mem_erase hb)
  have hgenC : AddSubgroup.closure (C:Set (ZMod Q))=⊤ := by
    have hg := AddMonoidHom.map_closure π.toAddMonoidHom (A:Set (ZMod (3*Q)))
    rw [hgen] at hg
    have htop : AddSubgroup.map π.toAddMonoidHom ⊤=⊤ := by
      ext x
      constructor
      · intro _; simp
      · intro _
        obtain ⟨b,hb⟩ := ZMod.castHom_surjective (dvd_mul_left Q 3) x
        exact ⟨b,by simp,hb⟩
    rw [htop] at hg
    have he : (C:Set (ZMod Q))=π '' (A:Set (ZMod (3*Q))) := by
      rw [←hπImage]
      exact Finset.coe_image
    rw [he]
    exact hg.symm
  have hchoice : ∀ c∈C, ∃ b∈B, π b=c := fun c hc => mem_image.mp hc
  choose! σ hσ using hchoice
  have hσπ : ∀ b∈B, σ (π b)=b := by
    intro b hb
    have h := hσ (π b) (mem_image_of_mem π hb)
    exact hi h.1 hb h.2
  have hσ0 : σ 0=0 := by simpa using hσπ 0 h0B
  have hsumB {M : Type} [AddCommMonoid M] (f : ZMod (3*Q)→M) :
      ∑ b∈B,f b=∑ c∈C,f (σ c) := by
    rw [sum_image hi]
    exact sum_congr rfl fun b hb => by rw [hσπ b hb]
  have hsplit {M : Type} [AddCommMonoid M] (f : ZMod (3*Q)→M) :
      ∑ b∈A,f b = (∑ b∈R,f b)+f 0+f a := by
    rw [sum_erase_add B f h0B]
    exact (sum_erase_add A f ha).symm
  have hsumπ (m : ZMod Q→ℕ) :
      ∑ c∈C,m c=(∑ b∈R,m (π b))+m 0 := by
    rw [sum_image hi]
    have h := sum_erase_add B (fun b => m (π b)) h0B
    simpa using h.symm
  have hweightπ (m : ZMod Q→ℕ) :
      ∑ c∈C,(m c:ZMod (3*Q))*σ c=∑ b∈R,(m (π b):ZMod (3*Q))*b := by
    rw [sum_image hi]
    have h : (∑ b∈B,(m (π b):ZMod (3*Q))*σ (π b))=
        ∑ b∈B,(m (π b):ZMod (3*Q))*b := by
      exact sum_congr rfl (fun b hb => by rw [hσπ b hb])
    rw [h]
    exact (sum_erase B (by simp)).symm
  have hsumA : ∑ b∈A,b=(∑ c∈C,σ c)+a := by
    calc
      _ = (∑ b∈B,b)+a := by simpa [B] using (sum_erase_add A (fun b=>b) ha).symm
      _ = _ := by rw [hsumB (fun b=>b)]
  let w (m : ZMod Q→ℕ) := ∑ c∈C,(m c:ZMod (3*Q))*σ c
  let target : ZMod (3*Q) := ∑ b∈A,b
  have hker (m : ZMod Q→ℕ) (hm : ∑ c∈C,(m c:ZMod Q)*c=∑ c∈C,c) :
      π (target-w m)=0 := by
    dsimp only [target,w]
    rw [hsumA,map_sub,map_add,hπa,add_zero,map_sum,map_sum]
    have h1 : (∑ c∈C,π (σ c))=∑ c∈C,c :=
      sum_congr rfl fun c hc => (hσ c hc).2
    have h2 : (∑ c∈C,π ((m c:ZMod (3*Q))*σ c))=∑ c∈C,(m c:ZMod Q)*c := by
      apply sum_congr rfl
      intro c hc
      rw [map_mul,map_natCast,(hσ c hc).2]
    rw [h1,h2,hm,sub_self]
  have hphase (m : ZMod Q→ℕ) :
      ∑ c∈C,((m c:ZMod (3*Q))-1)*σ c = w m-∑ c∈C,σ c := by
    simp [w,sub_mul,sum_sub_distrib]
  have htw : (2:ZMod (3*Q))*a=-a := by
    have h : (3:ZMod (3*Q))*a=0 := by simpa [nsmul_eq_mul] using ha3
    linear_combination h
  have hlift (m : ZMod Q→ℕ) (j k : ℕ)
      (hs : (∑ c∈C,m c)+j+k=A.card+m 0)
      (hw : w m+(j:ZMod (3*Q))*a=target) :
      j=1 ∧ k=1 ∧ ∀ b∈R,m (π b)=1 := by
    let M (b:ZMod (3*Q)) : ℕ := if b=a then j else if b=0 then k else m (π b)
    have hM_R : ∀ b∈R,M b=m (π b) := by
      intro b hb
      have h := mem_erase.mp hb
      have h' := mem_erase.mp h.2
      simp [M,h.1,h'.1]
    have hMa : M a=j := by simp [M]
    have hM0 : M 0=k := by simp [M,Ne.symm ha0]
    have hcounts : ∑ b∈A,M b=A.card := by
      rw [hsplit M,sum_congr rfl hM_R,hM0,hMa]
      have h := hsumπ m
      omega
    have hweighted : ∑ b∈A,(M b:ZMod (3*Q))*b=target := by
      rw [hsplit (fun b => (M b:ZMod (3*Q))*b)]
      simp only [mul_zero,add_zero,hMa]
      rw [sum_congr rfl (fun b hb => by rw [hM_R b hb]),←hweightπ m]
      exact hw
    have h := hv M hcounts hweighted
    exact ⟨by simpa [hMa] using h a ha,by simpa [hM0] using h 0 h0,
      fun b hb => by simpa [hM_R b hb] using h b (mem_of_mem_erase (mem_of_mem_erase hb))⟩
  refine ⟨C,σ,hc,h0C,hgenC,hσ0,fun c hc => (hσ c hc).2,?_,?_,?_⟩
  · intro m hs hw hm0 c hc
    obtain ⟨j,hj,hjδ⟩ : ∃ j : ℕ,j≤2 ∧ (j:ZMod (3*Q))*a=target-w m := by
      rcases kernel_three_class hQ (target-w m) a ha0 ha3 (hker m hw) with h|h|h
      · exact ⟨0,by decide,by simp [h]⟩
      · exact ⟨1,by decide,by simp [h]⟩
      · exact ⟨2,by decide,by rw [h]; simpa using htw⟩
    let k := m 0+1-j
    have hcounts : (∑ c∈C,m c)+j+k=A.card+m 0 := by rw [hs,←hcard]; dsimp [k]; omega
    have hweights : w m+(j:ZMod (3*Q))*a=target := by rw [hjδ]; ring
    obtain ⟨hJ,hK,hr⟩ := hlift m j k hcounts hweights
    by_cases hcz : c=0
    · subst c
      dsimp [k] at hK
      omega
    · obtain ⟨b,hb,hbc⟩ := mem_image.mp hc
      have hb0 : b≠0 := by
        intro h; subst b
        exact hcz (by simpa using hbc.symm)
      exact hbc ▸ hr b (mem_erase.mpr ⟨hb0,hb⟩)
  · intro m hs hw hm0
    have hkc := kernel_three_class hQ (target-w m) a ha0 ha3 (hker m hw)
    have hno (j k : ℕ) (hj : j+k=1) (hd : (j:ZMod (3*Q))*a=target-w m) : False := by
      have hcounts : (∑ c∈C,m c)+j+k=A.card+m 0 := by rw [hs,←hcard,hm0]; omega
      have hweights : w m+(j:ZMod (3*Q))*a=target := by rw [hd]; ring
      obtain ⟨hJ,hK,_⟩ := hlift m j k hcounts hweights
      omega
    rcases hkc with h|h|h
    · exact (hno 0 1 (by decide) (by simp [h])).elim
    · exact (hno 1 0 (by decide) (by simp [h])).elim
    · rw [hphase]
      change target-w m=-a at h
      unfold target at h
      rw [hsumA] at h
      have h3 : (3:ZMod (3*Q))*a=0 := by simpa [nsmul_eq_mul] using ha3
      linear_combination -h + h3
  · intro m hs _ hm0 he
    rw [hphase] at he
    have hcounts : (∑ c∈C,m c)+0+0=A.card+m 0 := by rw [hs,hcard,hm0]; omega
    have hweights : w m+(0:ℕ)*a=target := by
      dsimp only [target]
      rw [hsumA]
      push_cast
      linear_combination he
    obtain ⟨hJ,_,_⟩ := hlift m 0 0 hcounts hweights
    omega

private lemma phase_mod3 {Q : ℕ} (hQ : 0<Q) (C : Finset (ZMod Q))
    (labels : ZMod Q→ℕ) (m : ZMod Q→ℕ) (ε : ℤ)
    (hw : ∑ c∈C,(m c:ZMod Q)*c=∑ c∈C,c) :
    let carry := (∑ c∈C,((m c:ℤ)-1)*(c.val:ℤ))/(Q:ℤ)
    (∑ c∈C,((m c:ZMod (3*Q))-1)*((c.val+Q*labels c:ℕ):ZMod (3*Q))) =
      (((Q:ℤ)*ε:ℤ):ZMod (3*Q)) ↔
    (carry:ZMod 3)+∑ c∈C,((m c:ZMod 3)-1)*(labels c:ZMod 3)=(ε:ZMod 3) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  let r : ℤ := ∑ c∈C,((m c:ℤ)-1)*(c.val:ℤ)
  let B : ℤ := ∑ c∈C,((m c:ℤ)-1)*(labels c:ℤ)
  let s : ℤ := r/(Q:ℤ)+B
  have hr0 : (r:ZMod Q)=0 := by
    dsimp [r]
    push_cast
    simp only [ZMod.natCast_zmod_val,sub_mul,one_mul,sum_sub_distrib,hw,sub_self]
  have hd : (Q:ℤ)∣r := by
    have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 r Q).mp (by simpa using hr0.symm)
    simpa using hh
  have hq : (Q:ℤ)*(r/(Q:ℤ))=r := Int.mul_ediv_cancel' hd
  have hpoly : (∑ c∈C,((m c:ℤ)-1)*((c.val:ℤ)+(Q:ℤ)*(labels c:ℤ)))=r+(Q:ℤ)*B := by
    dsimp only [r,B]
    rw [Finset.mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro c hc
    ring
  have hs : (Q:ℤ)*s=r+(Q:ℤ)*B := by dsimp only [s]; rw [mul_add,hq]
  have hcast : (∑ c∈C,((m c:ZMod (3*Q))-1)*((c.val+Q*labels c:ℕ):ZMod (3*Q)))=
      (((Q:ℤ)*s:ℤ):ZMod (3*Q)) := by
    rw [hs,←hpoly]
    push_cast
    rfl
  have hcast3 : (s:ZMod 3) =
    ((r/(Q:ℤ):ℤ):ZMod 3)+∑ c∈C,((m c:ZMod 3)-1)*(labels c:ZMod 3) := by
    dsimp only [s,B]
    push_cast
    rfl
  dsimp only
  change _ ↔ ((r/(Q:ℤ):ℤ):ZMod 3)+_ = _
  rw [hcast,←hcast3,ZMod.intCast_eq_intCast_iff_dvd_sub,ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rw [show (3:ℤ)*(Q:ℤ)=(Q:ℤ)*3 by ring,←mul_sub,
    Int.mul_dvd_mul_iff_left (by exact_mod_cast hQ.ne')]

private lemma canonical_section {Q : ℕ} (hQ : 0<Q) {C : Finset (ZMod Q)}
    (σ : ZMod Q→ZMod (3*Q))
    (hσ : ∀ c∈C, (ZMod.castHom (dvd_mul_left Q 3) (ZMod Q)) (σ c)=c)
    (hσ0 : σ 0=0) :
    ∃ labels : ZMod Q→ℕ, labels 0=0 ∧
      (∀ c∈C,labels c<3) ∧
      (∀ c∈C, σ c=((c.val+Q*labels c:ℕ):ZMod (3*Q))) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (3*Q) := ⟨by positivity⟩
  let labels (c:ZMod Q) := (σ c).val/Q
  refine ⟨labels,by simp [labels,hσ0],?_,?_⟩
  · intro c hc
    exact (Nat.div_lt_iff_lt_mul hQ).mpr (ZMod.val_lt (σ c))
  · intro c hc
    have hm := hσ c hc
    rw [ZMod.castHom_apply,ZMod.cast_eq_val] at hm
    have hmod := congrArg ZMod.val hm
    rw [ZMod.val_natCast] at hmod
    have hdecomp : c.val+Q*labels c=(σ c).val := by
      rw [←hmod]
      exact Nat.mod_add_div _ _
    rw [hdecomp,ZMod.natCast_zmod_val]

private lemma torsion_code {Q : ℕ} (hQ : 0<Q) (a : ZMod (3*Q)) (ha0 : a≠0) (ha3 : 3 • a=0) :
    ∃ ε : ℕ, 1≤ε ∧ ε≤2 ∧ a=((Q*ε:ℕ):ZMod (3*Q)) := by
  have : NeZero (3*Q) := ⟨by positivity⟩
  have hz : ((3*a.val:ℕ):ZMod (3*Q))=0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    simpa [nsmul_eq_mul] using ha3
  have hd : Q∣a.val := (Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  obtain ⟨k,hk⟩ := hd
  have hk0 : 0<k := by
    by_contra! hn
    have hk' : k=0 := by omega
    rw [hk',mul_zero] at hk
    exact ha0 ((ZMod.val_eq_zero a).mp hk)
  have hlt := ZMod.val_lt a
  have hk3 : k≤2 := by
    by_contra! hn
    have := Nat.mul_le_mul_left Q (show 3≤k by omega)
    nlinarith
  exact ⟨k,hk0,hk3,by rw [←hk,ZMod.natCast_zmod_val]⟩

/-- No small quotient set with the requisite anchored uniqueness and ternary lift-label constraints. -/
def H1 : Prop := ∀ n Q : ℕ, 3 ≤ n → 0 < Q → 2^(n-2) ≤ Q → 3*Q < minModulus n →
  ∀ C : Finset (ZMod Q), C.card=n-1 → 0∈C → AddSubgroup.closure (C:Set (ZMod Q))=⊤ →
  ∀ ε : ℕ, 1 ≤ ε → ε ≤ 2 → ∀ labels : ZMod Q → ℕ, labels 0=0 →
  (∀ c∈C, labels c<3) →
  (∀ m : ZMod Q → ℕ, ∑ c∈C,m c=C.card →
    ∑ c∈C,(m c:ZMod Q)*c=∑ c∈C,c → 1 ≤ m 0 → ∀ c∈C,m c=1) →
  (∀ m : ZMod Q → ℕ, ∑ c∈C,m c=C.card →
    ∑ c∈C,(m c:ZMod Q)*c=∑ c∈C,c → m 0=0 →
    let carry := (∑ c∈C,((m c:ℤ)-1)*(c.val:ℤ))/(Q:ℤ)
    (carry:ZMod 3)+∑ c∈C,((m c:ZMod 3)-1)*(labels c:ZMod 3)=-(ε:ZMod 3)) →
  (∀ m : ZMod Q → ℕ, ∑ c∈C,m c=C.card+1 →
    ∑ c∈C,(m c:ZMod Q)*c=∑ c∈C,c → m 0=0 →
    let carry := (∑ c∈C,((m c:ℤ)-1)*(c.val:ℤ))/(Q:ℤ)
    (carry:ZMod 3)+∑ c∈C,((m c:ZMod 3)-1)*(labels c:ZMod 3)≠(ε:ZMod 3)) →
  False

/-- Exclude all remaining normalized sets, with no nonzero order-three pair difference. -/
def H2 : Prop := ∀ n N : ℕ, 2 ≤ n → 2^(n-1) ≤ N → N < minModulus n →
  ∀ A : Finset (ZMod N), A.card=n → 0∈A → AddSubgroup.closure (A:Set (ZMod N))=⊤ →
  (∀ a∈A,∀ b∈A,a≠b → 3 • (a-b)≠0) → ¬ IsValidMod A

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2.H2 := by
  classical
  intro h1 h2 n N hn hlo hhi A hA h0 hgen hv
  by_cases h3 : ∀ a∈A,∀ b∈A,a≠b → 3 • (a-b)≠0
  · exact h2 n N hn hlo hhi A hA h0 hgen h3 hv
  push_neg at h3
  obtain ⟨a,ha,b,hb,hab,hord3⟩ := h3
  have hN : 0<N := lt_of_lt_of_le (by positivity) hlo
  have : NeZero N := ⟨hN.ne'⟩
  have hNdiv : 3∣N := by
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hord3
    have hord : addOrderOf (a-b)=3 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hd with h|h
      · have hz : 1 • (a-b)=0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h])
        exact (hab (sub_eq_zero.mp (by simpa using hz))).elim
      · exact h
    have hd' := addOrderOf_dvd_card (x:=a-b)
    rw [hord,ZMod.card] at hd'
    exact hd'
  obtain ⟨Q,rfl⟩ := hNdiv
  have hQ : 0<Q := by omega
  have : NeZero Q := ⟨hQ.ne'⟩
  have hn3 : 3≤n := by
    by_contra! h
    have hn2 : n=2 := by omega
    rw [hn2] at hlo hhi
    norm_num [minModulus] at hlo hhi
    omega
  let A' := A.image (fun x => x-b)
  have hA'card : A'.card=n := by rw [card_image_of_injective _ sub_left_injective,hA]
  have hA'0 : 0∈A' := mem_image.mpr ⟨b,hb,sub_self b⟩
  have ha' : a-b∈A' := mem_image_of_mem _ ha
  have hA'valid : IsValidMod A' := OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_translate A b hv
  have hA'gen : AddSubgroup.closure (A':Set (ZMod (3*Q)))=⊤ := by
    apply top_unique
    rw [←hgen]
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    have hbneg : -b∈AddSubgroup.closure (A':Set (ZMod (3*Q))) := by
      apply AddSubgroup.subset_closure
      exact mem_coe.mpr (mem_image.mpr ⟨0,h0,by simp⟩)
    have hbmem := AddSubgroup.neg_mem _ hbneg
    have hx' : x-b∈AddSubgroup.closure (A':Set (ZMod (3*Q))) :=
      AddSubgroup.subset_closure (mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hx)))
    have h := AddSubgroup.add_mem _ hx' hbmem
    simpa using h
  obtain ⟨C,σ,hC,hC0,hCgen,hσ0,hσ,hweak,hsat,hzero⟩ :=
    phase_descent hQ A' hA'valid hA'0 hA'gen (a-b) ha' (sub_ne_zero.mpr hab) hord3
  rw [hA'card] at hC
  have hQlo : 2^(n-2)≤Q := by
    have h := weak_bound C hweak hC0
    rw [hC,show n-1-1=n-2 by omega] at h
    exact h
  obtain ⟨labels,hlabel0,hlabel,hsection⟩ := canonical_section hQ σ hσ hσ0
  obtain ⟨ε,hε1,hε2,hε⟩ := torsion_code hQ (a-b) (sub_ne_zero.mpr hab) hord3
  apply h1 n Q hn3 hQ hQlo hhi C hC hC0 hCgen ε hε1 hε2 labels hlabel0 hlabel hweak
  · intro m hs hw hm0
    have hh := hsat m hs hw hm0
    have he : (∑ c∈C,((m c:ZMod (3*Q))-1)*σ c) =
        ∑ c∈C,((m c:ZMod (3*Q))-1)*((c.val+Q*labels c:ℕ):ZMod (3*Q)) :=
      sum_congr rfl (fun c hc => by rw [hsection c hc])
    rw [he,hε] at hh
    have hh' : (∑ c∈C,((m c:ZMod (3*Q))-1)*((c.val+Q*labels c:ℕ):ZMod (3*Q))) =
        (((Q:ℤ)*(-(ε:ℤ)):ℤ):ZMod (3*Q)) := by
      push_cast
      push_cast at hh
      simpa using hh
    have h := (phase_mod3 hQ C labels m (-(ε:ℤ)) hw).mp hh'
    push_cast at h
    exact h
  · intro m hs hw hm0
    dsimp only
    intro hph
    have hh := (phase_mod3 hQ C labels m (ε:ℤ) hw).mpr (by simpa using hph)
    apply hzero m hs hw hm0
    rw [hε]
    have he : (∑ c∈C,((m c:ZMod (3*Q))-1)*σ c) =
        ∑ c∈C,((m c:ZMod (3*Q))-1)*((c.val+Q*labels c:ℕ):ZMod (3*Q)) :=
      sum_congr rfl (fun c hc => by rw [hsection c hc])
    rw [he]
    push_cast at hh ⊢
    exact hh

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3
