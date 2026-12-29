module

public import Proofs.Labels

@[expose] public section

namespace JSJLocal

open Monoid Equiv Set

variable {A : Type} [Group A] {S : Set (Free A)}

def restricted (hS : ∀ a x, x ∈ S → Coprod.inl a * x ∈ S) : A →* Perm S where
  toFun a := {
    toFun x := ⟨Coprod.inl a * x.val, hS _ _ x.property⟩
    invFun x := ⟨Coprod.inl a⁻¹ * x.val, hS _ _ x.property⟩
    left_inv x := Subtype.ext (by simp)
    right_inv x := Subtype.ext (by simp)
  }
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_assoc]

variable {N : ℕ} [Fintype S]

def labels (ℓ : Free A → ZMod N) (hi : InjOn ℓ S) : S ↪ ZMod N :=
  ⟨fun x => ℓ x.val, fun x y h => Subtype.ext (hi x.property y.property h)⟩

noncomputable def act (hS : ∀ a x, x ∈ S → Coprod.inl a * x ∈ S)
    (ℓ : Free A → ZMod N) (hi : InjOn ℓ S) : Free A →* Perm (ZMod N) := by
  classical
  exact Coprod.lift ((Perm.extendDomainHom (labels ℓ hi).toEquivRange).comp (restricted hS))
    (zpowersHom _ (Equiv.addLeft 1))

theorem act_on (hS : ∀ a x, x ∈ S → Coprod.inl a * x ∈ S)
    (ℓ : Free A → ZMod N) (hi : InjOn ℓ S) (a : A) (x : Free A) (hx : x ∈ S) :
    act hS ℓ hi (Coprod.inl a) (ℓ x) = ℓ (Coprod.inl a * x) := by
  classical
  exact Perm.extendDomain_apply_image (restricted hS a) (labels ℓ hi).toEquivRange ⟨x, hx⟩

theorem act_off (hS : ∀ a x, x ∈ S → Coprod.inl a * x ∈ S)
    (ℓ : Free A → ZMod N) (hi : InjOn ℓ S) (a : A) (x : ZMod N)
    (hx : x ∉ range (labels ℓ hi)) : act hS ℓ hi (Coprod.inl a) x = x := by
  classical
  exact Perm.extendDomain_apply_not_subtype (restricted hS a) (labels ℓ hi).toEquivRange hx

theorem act_shift (hS : ∀ a x, x ∈ S → Coprod.inl a * x ∈ S)
    (ℓ : Free A → ZMod N) (hi : InjOn ℓ S) (n : ℤ) (x : ZMod N) :
    act hS ℓ hi (shift A n) x = (n : ZMod N) + x := by
  induction n using Int.inductionOn' (b := 0) with
  | zero => simp [shift_zero]
  | succ k _ ih =>
    rw [add_comm, shift_add, map_mul, Perm.mul_apply, ih, act, shift,
      Coprod.lift_apply_inr, zpowersHom_apply]
    change (Equiv.addLeft (1 : ZMod N) ^ (1 : ℤ)) _ = _
    simp [add_assoc]
  | pred k _ ih =>
    have H : shift A k = shift A 1 * shift A (k - 1) := by
      rw [← shift_add, show 1+(k-1)=k by omega]
    rw [H, map_mul, Perm.mul_apply] at ih
    have H1 : act hS ℓ hi (shift A 1) = Equiv.addLeft 1 := by
      rw [act, shift, Coprod.lift_apply_inr, zpowersHom_apply]
      exact zpow_one _
    rw [H1] at ih
    change (1 : ZMod N) + _ = _ at ih
    rw [Int.cast_sub, Int.cast_one]
    rw [← add_right_inj (1 : ZMod N), ih]
    abel

end JSJLocal
