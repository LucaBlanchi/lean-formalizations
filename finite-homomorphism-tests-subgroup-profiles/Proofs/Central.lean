module

public import Proofs.SiblingGroup
public import Mathlib.GroupTheory.Frattini

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}

namespace G
open scoped commutatorElement

lemma p_group (C : Frame p K) (a : K) : IsPGroup p (G C a) :=
  isPGroup_iff_exists_pow_pow_eq_one.mpr ⟨2,fun x => by
    rw [pow_two,pow_mul,p_pow x,z_p]⟩

instance : Group.IsNilpotent (G C a) := (p_group C a).isNilpotent

def V (C : Frame p K) (a : K) : Subgroup (G C a) where
  carrier := {x | x.t = 0}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change x.t = 0 at hx
    change y.t = 0 at hy
    change x.t+y.t = 0
    rw [hx,hy,zero_add]
  inv_mem' {x} hx := by
    change x.t = 0 at hx
    change -x.t = 0
    erw [hx,neg_zero]; rfl

def Z (C : Frame p K) (a : K) : Subgroup (G C a) where
  carrier := Set.range (z C a)
  one_mem' := ⟨0,z_zero⟩
  mul_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_,(z_mul x y).symm⟩
  inv_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨_,(z_inv x).symm⟩

lemma memV {x : G C a} : x ∈ V C a ↔ x.t = 0 := Iff.rfl
lemma memZ {x : G C a} : x ∈ Z C a ↔ x.t = 0 ∧ C.top x.v = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨rfl,C.ts _⟩
  · rintro ⟨ht,hv⟩
    obtain ⟨z,hz⟩ := (C.exactness _).mp hv
    exact ⟨z,G.ext hz ht.symm⟩

lemma eq_inc {x : G C a} (h : x.t = 0) : x = inc C a x.v := G.ext rfl h

lemma comm (x y : G C a) : ⁅x,y⁆ = z C a (defect x y) := by
  rw [commutatorElement_def,conj,mul_inv_cancel_right]

lemma comm_eq (ha : a ≠ 0) (C : Frame p K) : commutator (G C a) = Z C a := by
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    intro x _ y _
    exact ⟨_,(comm x y).symm⟩
  rintro _ ⟨w,rfl⟩
  obtain ⟨u,hu⟩ := C.onto (w/a)
  have he : ⁅pivot C a 0,inc C a u⁆ = z C a w := by
    rw [comm]
    simp [defect,hu,mul_div_cancel₀ _ ha]
  rw [← he]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma center (ha : a ≠ 0) (C : Frame p K) : Subgroup.center (G C a) = Z C a := by
  ext x
  constructor
  · intro hx
    have e (y : G C a) : defect y x = 0 := by
      apply z_inj (C := C) (a := a)
      rw [← comm,commutatorElement_def,Subgroup.mem_center_iff.mp hx y,mul_inv_cancel_right,
        mul_inv_cancel,z_zero]
    obtain ⟨u,hu⟩ := C.onto 1
    have ht := e (inc C a u)
    have hv := e (pivot C a 0)
    simp [defect,hu,ha] at ht hv
    exact memZ.mpr ⟨ht,hv⟩
  · rintro ⟨w,rfl⟩
    exact Subgroup.mem_center_iff.mpr fun y => mul_inv_eq_iff_eq_mul.mp (conj_z y w)

lemma Z_ne_bot (C : Frame p K) (a : K) : Z C a ≠ ⊥ := by
  intro h
  have he : z C a 1 ∈ Z C a := ⟨_,rfl⟩
  rw [h,Subgroup.mem_bot] at he
  exact one_ne_zero (z_inj (he.trans z_zero.symm))

lemma Z_ne_top (C : Frame p K) (a : K) : Z C a ≠ ⊤ := by
  intro h
  have he : pivot C a 0 ∈ Z C a := h.symm ▸ Subgroup.mem_top _
  exact one_ne_zero (memZ.mp he).1

lemma class_two (ha : a ≠ 0) (C : Frame p K) : Group.nilpotencyClass (G C a) = 2 := by
  have he : Subgroup.upperCentralSeries (G C a) 2 = ⊤ := by
    apply top_unique
    intro x _
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro y
    rw [Subgroup.upperCentralSeries_one,center ha,comm]
    exact ⟨_,rfl⟩
  have hn : Subgroup.upperCentralSeries (G C a) 1 ≠ ⊤ := by
    rw [Subgroup.upperCentralSeries_one,center ha]
    exact Z_ne_top _ _
  unfold Ne at hn
  rw [Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le] at he hn
  omega

lemma exponent (C : Frame p K) (a : K) : Monoid.exponent (G C a) = p^2 := by
  have hd : Monoid.exponent (G C a) ∣ p^2 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x => by rw [pow_two,pow_mul,p_pow x,z_p]
  obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow (Fact.out (p := p.Prime))).mp hd
  have hn : ¬ Monoid.exponent (G C a) ∣ p := by
    intro hh
    obtain ⟨v,hv⟩ := C.onto 1
    have e := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hh (inc C a v)
    rw [inc_p,hv] at e
    exact one_ne_zero (z_inj (e.trans z_zero.symm))
  rw [h] at hn
  have hl : ¬ k ≤ 1 := fun e => hn (by simpa only [pow_one] using pow_dvd_pow p e)
  exact (show k = 2 by omega) ▸ h

lemma abelian (C : Frame p K) (a : K) : IsMulCommutative (V C a) := by
  apply IsMulCommutative.of_comm
  intro x y
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  rw [eq_inc (memV.mp x.2),eq_inc (memV.mp y.2),inc_mul,inc_mul,add_comm]

lemma index (C : Frame p K) (a : K) : (V C a).index = p := by
  let e : V C a ≃ C.V := {
    toFun x := x.val.v
    invFun u := ⟨inc C a u,rfl⟩
    left_inv x := Subtype.ext (eq_inc (memV.mp x.2)).symm
    right_inv _ := rfl }
  have ht := (V C a).card_mul_index
  rw [Nat.card_congr e,card] at ht
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos ht

end G
end TwoProfiles.Siblings
