module

public import Proofs.CubeReduction
public import Proofs.ScaledAction

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
open ProfiniteFibres.Dilation ProfiniteFibres.Affine
variable {A : Type} [CommGroup A] {j : RankFour →* A} {m : ℕ}

lemma Alt.left_power (f : Alt A (ZMod m)) (x y : A) (n : ℕ) :
    f.B (x^n) y = (n:ZMod m) * f.B x y := by
  induction n with
  | zero =>
    have h := f.mul 1 1 y
    rw [one_mul] at h
    simpa using (add_left_cancel (h.symm.trans (add_zero _).symm))
  | succ n ih => rw [pow_succ,f.mul,ih,Nat.cast_succ]; ring

lemma Alt.right_power (f : Alt A (ZMod m)) (x y : A) (n : ℕ) :
    f.B x (y^n) = (n:ZMod m) * f.B x y := by
  rw [f.swap,f.left_power,f.swap y]; ring

lemma Alt.extend (f : Alt A (ZMod m)) (h : Localized j) (hm : m.Coprime q)
    (u : MulAut A) (hu : ∀ x y, f.B (u (j x)) (u (j y)) = f.B (j x) (j y)) :
    ∀ x y, f.B (u x) (u y) = f.B x y := by
  intro x y
  obtain ⟨k,a,ha⟩ := h.clear x
  obtain ⟨l,b,hb⟩ := h.clear y
  have he := hu a b
  rw [← ha,← hb,map_pow,map_pow,f.left_power,f.right_power,f.left_power,f.right_power] at he
  have hc : IsUnit (q:ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hm.symm
  simp only [Nat.cast_pow] at he
  exact (hc.pow l).mul_right_inj.mp ((hc.pow k).mul_right_inj.mp he)

def character (hm : m.Coprime q) : Torus →* (ZMod m)ˣ where
  toFun t := (ZMod.unitOfCoprime 2 (hm.of_dvd_right (by decide)).symm) ^ t.1.toAdd *
    (ZMod.unitOfCoprime odd (hm.of_dvd_right (by decide)).symm) ^ t.2.toAdd
  map_one' := by simp
  map_mul' := by intro x y; simp [zpow_add]; ac_rfl

lemma scaling (f : Alt A (ZMod m)) (hm : m.Coprime q) {δ : Torus →* MulAut A}
    (hd : Scales δ) (t : Torus) (a b : A) :
    f.B (δ t a) (δ t b) = (character hm t : ZMod m)^2 * f.B a b := by
  have ht : t ∈ Subgroup.closure ({Dilation.first,Dilation.second} : Set Torus) := by rw [generates]; trivial
  induction ht using Subgroup.closure_induction generalizing a b with
  | mem t ht =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · rw [hd.1,hd.1,f.left_power,f.right_power]
      simp [character,Dilation.first]; ring
    rw [hd.2,hd.2,f.left_power,f.right_power]
    simp [character,Dilation.second]; ring
  | one => simp
  | mul t u _ _ h₁ h₂ =>
    rw [map_mul,MulAut.mul_apply,MulAut.mul_apply,h₁,h₂,map_mul,Units.val_mul]; ring
  | inv t _ h =>
    specialize h (δ t⁻¹ a) (δ t⁻¹ b)
    rw [← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,
      MulAut.one_apply,MulAut.one_apply] at h
    rw [h,← mul_assoc,← mul_pow,← Units.val_mul,← map_mul,inv_mul_cancel,map_one]
    simp

end Chains
end ProfiniteFibres.Ordinary
