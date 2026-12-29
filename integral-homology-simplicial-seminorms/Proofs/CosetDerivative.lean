module

public import Proofs.AmalgamControl

@[expose] public section

namespace ZeroSeminorm.Cut

open Diagonal.Amalgam FiniteControl
open scoped Classical
noncomputable section

variable {A H J G : Type} [Group A] [Group H] [Group J] [Group G]

def flag (S : Subgroup G) (z : G) : ℤ := if z ∈ S then 1 else 0

theorem flag_eq (S : Subgroup G) {g : G} (hg : g ∈ S) (z : G) :
    flag S (g⁻¹*z) = flag S z := by
  unfold flag
  rw [S.mul_mem_cancel_left (S.inv_mem hg)]

def rotate (a : G → ℤ) : G →* Equiv.Perm (G → ℤ) where
  toFun g :=
    { toFun := fun f z => a (g⁻¹*z) - a z + f (g⁻¹*z)
      invFun := fun f z => a (g*z) - a z + f (g*z)
      left_inv := fun f => by funext z; simp;omega
      right_inv := fun f => by funext z; simp;omega }
  map_one' := by ext f z; simp
  map_mul' x y := by ext f z; simp [mul_assoc];omega

/-- A crossed homomorphism counting changes of edge cosets. -/
structure Derivative (e : H →* G) (S : Subgroup H) where
  D : G → G → ℤ
  inj : Function.Injective e
  cocycle : ∀ x y z, D (x*y) z = D x z + D y (x⁻¹*z)
  on_e : ∀ a z, D (e a) z = flag (S.map e) ((e a)⁻¹*z) - flag (S.map e) z
  generated : ∀ P : G → Prop, P 1 → (∀ x, P x → ∀ a, P (x*e a)) →
    (∀ x, P x → ∀ y, D y = 0 → P (x*y)) → ∀ x, P x

variable {u : A →* H} {v : A →* J}

theorem by_syllables (u : A →* H) (v : A →* J) (P : join u v → Prop)
    (h : P 1) (he : ∀ x, P x → ∀ a, P (x*enter u v a))
    (hj : ∀ x, P x → ∀ b, P (x*guest u v b)) (x : join u v) : P x := by
  suffices hh : ∀ y, P y → P (y*x) from by simpa using hh 1 h
  induction x using Monoid.PushoutI.induction_on with
  | of i t =>
    cases i
    · exact fun y hy => he y hy _
    · exact fun y hy => hj y hy _
  | base a =>
    rw [← Monoid.PushoutI.of_apply_eq_base _ false]
    exact fun y hy => he y hy _
  | mul x y hx hy =>
    intro z hz
    rw [← mul_assoc]
    exact hy _ (hx _ hz)

def cut (hu : Function.Injective u) (hv : Function.Injective v) :
    Derivative (enter u v) u.range := by
  let G := join u v
  let p := enter u v
  let q := guest u v
  let S := u.range.map p
  let X := (rotate (flag S)).comp p
  let Y := (rotate 0).comp q
  have he (a : A) : X (u a) = Y (v a) := by
    ext f z
    change flag S ((p (u a))⁻¹*z) - _ + _ = (0:ℤ)-0+f ((q (v a))⁻¹*z)
    rw [flag_eq _ (show p (u a) ∈ S from ⟨_,⟨a,rfl⟩,rfl⟩),sub_self,sub_self]
    change 0 + f ((p (u a))⁻¹*z) = _
    rw [matching]
  let w := (amalgamate u v X Y he).choose
  have h₁ := (amalgamate u v X Y he).choose_spec.1
  have h₂ := (amalgamate u v X Y he).choose_spec.2
  have affine (x : join u v) : ∀ (f : join u v → ℤ) z,
      w x f z = w x 0 z + f (x⁻¹*z) := by
    induction x using by_syllables u v with
    | h => intros; simp
    | he x hx a =>
      intro f z
      rw [map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hx (w _ f) z,hx (w _ 0) z]
      unfold w
      rw [h₁]
      simp [X,p,rotate,mul_assoc,add_assoc]
    | hj x hx a =>
      intro f z
      rw [map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hx (w _ f) z,hx (w _ 0) z]
      unfold w
      rw [h₂]
      simp [Y,q,rotate,mul_assoc]
  refine ⟨fun x => w x 0,Monoid.PushoutI.of_injective (diagram_inj hu hv) false,?_,?_,?_⟩
  · intro x y z
    rw [map_mul,Equiv.Perm.mul_apply,affine]
  · intro a z
    unfold w
    rw [h₁]
    simp [X,p,rotate,S]
  · intro P h hc hl
    apply by_syllables u v P h hc
    intro x hx b
    apply hl _ hx
    unfold w
    rw [h₂]
    ext z
    simp [Y,rotate]

end
end ZeroSeminorm.Cut
