module

public import Proofs.CutAxes

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests H
open scoped commutatorElement
variable {n : ℕ} {K : Type} [Field K] [Algebra F K] {a b : K}

namespace Cut
variable {C : Cut a} (f : C.P →* H 2 b)

def R (u : K) := lin b (f (C.lift u)).d

lemma dzero {x : C.P} (hx : x.val.u = 0) : x.val.d = 1 := by
  obtain ⟨hu,hw,_⟩ := (C.mem x.val).mp x.2
  rw [hx,mul_zero,map_zero] at hw
  rw [hx,map_zero] at hu
  exact Multiplicative.toAdd.injective (Prod.ext hw.symm hu.symm)

lemma image_u {x y : C.P} (h : x.val.u = y.val.u) : (f x).u = (f y).u := by
  have hh : (x*y⁻¹).val.u = 0 := by
    change (x.val*y.val⁻¹).u = 0
    rw [u_mul,u_inv,h,add_neg_cancel]
  have e := (C.upper_zero f _ hh (dzero hh)).1
  rwa [map_mul,map_inv,u_mul,u_inv,← sub_eq_add_neg,sub_eq_zero] at e

def top : K →+ K where
  toFun x := (f (C.lift x)).u
  map_zero' := (image_u f (x := C.lift 0) (y := 1) rfl).trans (by rw [map_one,u_one])
  map_add' x y :=
    (image_u f (x := C.lift (x+y)) (y := C.lift x*C.lift y) rfl).trans
      (by rw [map_mul,u_mul])

lemma square_lift (u : K) : f (C.lift u ^ 2) = z 2 b (R f u * top f u) := by
  rw [map_pow,square rfl]; rfl

lemma comm_lift (u v : K) :
    f ⁅C.lift u,C.lift v⁆ = z 2 b (R f u * top f v - R f v * top f u) := by
  rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,← commutatorElement_def,
    H.comm]; rfl

lemma R_one (hi : Function.Injective f) : R f 1 ≠ 0 ∧ top f 1 ≠ 0 := by
  have hn : R f 1 * top f 1 ≠ 0 := by
    intro hz
    have e := square_lift f 1
    rw [hz,z_zero,← f.map_one] at e
    have h : (C.lift 1).val ^ 2 = 1 := congrArg Subtype.val (hi e)
    rw [C.square_x] at h
    exact one_ne_zero (z_inj (h.trans z_zero.symm))
  exact mul_ne_zero_iff.mp hn

lemma top_some [Finite K] (h : 16 < Nat.card K) (hi : Function.Injective f) :
    ∃ t, C.U t ∧ top f t ≠ 0 := by
  by_contra! hz
  obtain ⟨u,v,hu,hv,hn,he⟩ := C.two_U h (fun t => (f (C.lift t)).d)
  have heq : R f u = R f v := congrArg (lin b) he
  have e : ⁅C.lift 1,C.lift u⁆ = ⁅C.lift 1,C.lift v⁆ := by
    apply hi
    rw [comm_lift,comm_lift,hz _ hu,hz _ hv,heq]
  have h' : ⁅(C.lift 1).val,(C.lift u).val⁆ = ⁅(C.lift 1).val,(C.lift v).val⁆ :=
    congrArg Subtype.val e
  rw [C.comm_t hu,C.comm_t hv] at h'
  exact hn (z_inj h')

lemma R_zero [Finite K] (h : 16 < Nat.card K) (hi : Function.Injective f)
    {w : K} (hw : C.U w) : R f w = 0 := by
  obtain ⟨t,ht,hn⟩ := top_some f h hi
  have he : (C.lift t)^2 = 1 := by
    apply Subtype.ext
    change (C.lift t).val^2 = 1
    rw [square rfl,C.on_U ht,lin_one,zero_mul,z_zero]
  have eq := square_lift f t
  rw [he,map_one] at eq
  have hz : R f t = 0 := (mul_eq_zero.mp (z_inj (eq.symm.trans z_zero.symm))).resolve_right hn
  have e : ⁅C.lift w,C.lift t⁆ = 1 := by
    apply Subtype.ext
    change ⁅(C.lift w).val,(C.lift t).val⁆ = 1
    rw [H.comm,C.on_U ht,C.on_U hw,lin_one,zero_mul,zero_mul,sub_zero,z_zero]
  have eq := comm_lift f w t
  rw [e,map_one,hz,zero_mul,sub_zero] at eq
  exact (mul_eq_zero.mp (z_inj (eq.symm.trans z_zero.symm))).resolve_right hn

end Cut
end TwoProfiles.Planes
