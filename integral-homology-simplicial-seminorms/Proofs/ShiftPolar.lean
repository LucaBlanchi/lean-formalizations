module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ZeroSeminorm.Polar

variable {A : Type*} [AddCommGroup A] (N : AddGroupSeminorm A)

def dominated (H : AddSubgroup (A × ℝ)) : Prop := ∀ w ∈ H, w.2 ≤ N w.1

theorem positive (a : A) : 0 ≤ N a := by
  have h := map_add_le_add N a (-a)
  rw [add_neg_cancel,map_zero N,map_neg_eq_map N] at h
  linarith

theorem extend_one (H : AddSubgroup (A × ℝ)) (h : dominated N H)
    (x : A) : ∃ t : ℝ, dominated N (H ⊔ AddSubgroup.zmultiples (x,t)) := by
  let L : Set ℝ := {a | ∃ (v : A × ℝ) (_ : v ∈ H) (m : ℤ), 0 < m ∧
    a = (v.2 - N (v.1 - m • x)) / m}
  let U : Set ℝ := {a | ∃ (w : A × ℝ) (_ : w ∈ H) (n : ℤ), 0 < n ∧
    a = (N (w.1 + n • x) - w.2) / n}
  have low : L.Nonempty := ⟨_,0,H.zero_mem,1,by decide,rfl⟩
  have up : U.Nonempty := ⟨_,0,H.zero_mem,1,by decide,rfl⟩
  have inc (a : ℝ) (ha : a ∈ L) (b : ℝ) (hb : b ∈ U) : a ≤ b := by
    obtain ⟨v,hv,m,hm,rfl⟩ := ha
    obtain ⟨w,hw,n,hn,rfl⟩ := hb
    rw [div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hn)]
    have B := h _ (H.add_mem (H.zsmul_mem hv n) (H.zsmul_mem hw m))
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_snd,Prod.smul_fst,zsmul_eq_mul] at B
    have e : n • v.1 + m • w.1 = n • (v.1 - m • x) + m • (w.1 + n • x) := by
      rw [smul_add,smul_sub,smul_comm n m x]
      abel
    have D (y : A) (d : ℤ) (hd : 0 < d) : N (d • y) ≤ d * N y := by
      obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
      simp only [natCast_zsmul,Int.cast_natCast]
      clear hd
      induction k with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
        exact (N.add_le' _ _).trans (add_le_add ih le_rfl)
    rw [e] at B
    have R := B.trans ((N.add_le' _ _).trans (add_le_add (D _ n hn) (D _ m hm)))
    linarith
  obtain ⟨t,ht,hu⟩ := exists_between_of_forall_le low up inc
  refine ⟨t,?_⟩
  intro z hz
  obtain ⟨v,hv,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hz
  obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_snd,Prod.smul_fst,zsmul_eq_mul]
  rcases lt_trichotomy 0 m with hm|rfl|hm
  · have Ht := hu (show (N (v.1 + m • x) - v.2) / m ∈ U from ⟨v,hv,m,hm,rfl⟩)
    linarith [(le_div_iff₀ (by exact_mod_cast hm)).mp Ht]
  · simpa using h _ hv
  · have hm' : 0 < -m := by omega
    have Ht := ht (show (v.2 - N (v.1 - (-m) • x)) / (-m:ℤ) ∈ L from ⟨v,hv,-m,hm',rfl⟩)
    have R := (div_le_iff₀ (by exact_mod_cast hm')).mp Ht
    rw [neg_smul,sub_neg_eq_add,Int.cast_neg] at R
    linarith

theorem support (hom : ∀ (k : ℤ) a, N (k • a) = |(k:ℝ)| * N a) (a : A) :
    ∃ f : A →+ ℝ, (∀ b, |f b| ≤ N b) ∧ f a = N a := by
  let P := AddSubgroup.zmultiples (a,N a)
  have base : dominated N P := by
    intro w hw
    obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    simp only [Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul,hom]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (positive N _)
  have chains (c : Set (AddSubgroup (A × ℝ))) (hc : c ⊆ {J | dominated N J})
      (hs : IsChain (· ≤ ·) c) (J : AddSubgroup (A × ℝ)) (hj : J ∈ c) :
      ∃ U ∈ {J | dominated N J}, ∀ V ∈ c, V ≤ U := by
    have : Nonempty c := ⟨⟨J,hj⟩⟩
    refine ⟨⨆ i : c, i.val,?_,fun V hv => le_iSup (fun i : c => i.val) ⟨V,hv⟩⟩
    intro w hw
    have d : Directed (· ≤ ·) (fun i : c => i.val) := by
      intro i j
      obtain ⟨k,hk,h₁,h₂⟩ := hs.directedOn _ i.property _ j.property
      exact ⟨⟨k,hk⟩,h₁,h₂⟩
    obtain ⟨i,hi⟩ := (AddSubgroup.mem_iSup_of_directed d).mp hw
    exact (show dominated N i.val from hc i.property) w hi
  obtain ⟨H,hp,h⟩ := zorn_le_nonempty₀ _ chains P base
  have hd : dominated N H := h.1
  have E (x : A) : ∃ t, (x,t) ∈ H := by
    obtain ⟨t,ht⟩ := extend_one N H hd x
    exact ⟨t,AddSubgroup.zmultiples_le.mp (le_sup_right.trans (h.2 ht le_sup_left))⟩
  choose f hf using E
  have eq (x : A) (t : ℝ) (ht : (x,t) ∈ H) : f x = t := by
    have B := hd _ (H.sub_mem (hf x) ht)
    have C := hd _ (H.sub_mem ht (hf x))
    simp only [Prod.fst_sub,Prod.snd_sub,sub_self,map_zero N] at B C
    linarith
  refine ⟨⟨⟨f,eq _ _ H.zero_mem⟩,fun x y => eq _ _ (H.add_mem (hf x) (hf y))⟩,?_,
    eq a _ (hp (AddSubgroup.mem_zmultiples _))⟩
  intro x
  have e := hd _ (H.neg_mem (hf x))
  rw [Prod.fst_neg,Prod.snd_neg,map_neg_eq_map N] at e
  exact abs_le.mpr ⟨neg_le.mp e,hd _ (hf x)⟩

end ZeroSeminorm.Polar
