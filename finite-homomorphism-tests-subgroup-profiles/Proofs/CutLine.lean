module

public import Proofs.CutMap

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests H
open scoped commutatorElement
variable {n : ℕ} {K : Type} [Field K] [Algebra F K] {a b : K}

namespace Cut
variable {C : Cut a} (f : C.P →* H 2 b) [Finite K]
  (h : 16 < Nat.card K) (hi : Function.Injective f)
include h hi

lemma image_z {w : C.P} {u : K} (hw : w.val = z 2 a u) :
    f w = z 2 b (R f 1 * top f u) := by
  let c := C.l (a*u)
  have hv : C.l u = 0 := (C.z_mem u).mp (hw ▸ w.property)
  have hu : C.U (u-c • 1) := by
    constructor
    · erw [map_sub,map_smul,hv,C.one,smul_zero,sub_zero]
    · erw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,C.alpha,smul_eq_mul,mul_one,sub_self]
  have he : w = ⁅C.lift 1,C.lift (u-c • 1)⁆ * (C.lift 1^2)^c.val := by
    apply Subtype.ext
    change w.val = ⁅(C.lift 1).val,(C.lift _).val⁆ * ((C.lift 1).val^2)^c.val
    rw [C.comm_t hu,C.square_x,z_pow,← Nat.cast_smul_eq_nsmul F,ZMod.natCast_zmod_val,
      z_mul,sub_add_cancel,hw]
  rw [he,map_mul,comm_lift,map_pow,square_lift,z_pow,z_mul,R_zero f h hi hu,zero_mul,sub_zero,
    ← Nat.cast_smul_eq_nsmul F,ZMod.natCast_zmod_val,map_sub,ZMod.map_smul,mul_sub,
    mul_smul_comm,sub_add_cancel]

lemma image_U {u : K} (hu : C.U u) : R f 1 * top f (a*u) = R f C.y * top f u := by
  have he : ⁅C.lift C.y,C.lift u⁆.val = z 2 a (a*u) := by
    change ⁅(C.lift C.y).val,(C.lift u).val⁆ = _
    rw [H.comm,C.on_Y,C.on_U hu,lin_j,lin_one,zero_mul,sub_zero]; rfl
  have e := image_z f h hi he
  rw [comm_lift,R_zero f h hi hu,zero_mul,sub_zero] at e
  exact z_inj e.symm

lemma image_Y : R f 1 * top f (a*C.y) = R f C.y * top f C.y := by
  have he : (C.lift C.y ^ 2).val = z 2 a (a*C.y) := by
    change (C.lift C.y).val^2 = _
    rw [square rfl,C.on_Y,lin_j]; rfl
  have e := image_z f h hi he
  rw [square_lift] at e
  exact z_inj e.symm

lemma image_X : R f 1 * top f a = R f C.y * top f 1 := by
  have he : ⁅C.lift 1,C.lift C.y⁆.val = z 2 a (C.y-a) := by
    change ⁅(C.lift 1).val,(C.lift C.y).val⁆ = _
    rw [H.comm,C.on_Y,C.on_X,lin_i,lin_j,one_mul]; simp [lift]
  have e := image_z f h hi he
  rw [comm_lift,map_sub,mul_sub] at e
  exact sub_right_inj.mp (z_inj e.symm)

lemma image_all (u : K) : R f 1 * top f (a*u) = R f C.y * top f u := by
  have e := image_U f h hi (C.core_U u)
  rw [core,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,map_sub,map_sub,
    map_sub,map_sub,ZMod.map_smul,ZMod.map_smul,ZMod.map_smul,ZMod.map_smul,mul_sub,mul_sub,
    mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_smul_comm,
    image_Y f h hi,image_X f h hi] at e
  exact sub_left_inj.mp (sub_left_inj.mp e)

end Cut
end TwoProfiles.Planes
