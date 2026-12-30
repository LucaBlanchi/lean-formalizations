module

public import Proofs.RegularRF
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter Monoid FreeBase SemidirectProduct

variable {Y K : Type} [Group K]

def move (z : K) (n : ℕ) : Letters (Y ⊕ Y) K → Letters (Y ⊕ Y) K
  | (a,.inl y) => (a,.inl y)
  | (a,.inr y) => (a*z^n,.inl y)

def separates {A B : Type} [Group A] [Group B] (f : ℕ → A →* B) :=
  ∀ x : A, x ≠ 1 → ∀ᶠ n in atTop, f n x ≠ 1

variable (z : K) (hz : Function.Injective (fun n : ℕ => z^n))

include hz in
lemma move_distinct (x y : Letters (Y ⊕ Y) K) :
    ∀ᶠ n in atTop, move z n x = move z n y → x = y := by
  have large (a b : K) : ∀ᶠ n : ℕ in atTop, a * z^n ≠ b := by
    by_cases h : ∃ n : ℕ, a*z^n = b
    · obtain ⟨i,rfl⟩ := h
      filter_upwards [eventually_gt_atTop i] with n hn he
      exact hn.ne (hz (mul_left_cancel he)).symm
    exact Eventually.of_forall (fun n he => h ⟨n,he⟩)
  rcases x with ⟨a,x|x⟩ <;> rcases y with ⟨b,y|y⟩ <;>
    filter_upwards [large a b,large b a] with i h₁ h₂ <;>
    simp [move,h₁,Ne.symm h₂]

include hz in
lemma move_inj (S : Set (Letters (Y ⊕ Y) K)) (h : S.Finite) :
    ∀ᶠ n in atTop, Set.InjOn (move z n) S := by
  have := h.to_subtype
  have e : ∀ᶠ n in atTop, ∀ x y : S, move z n x.val = move z n y.val → x.val = y.val :=
    eventually_all.mpr fun x => eventually_all.mpr fun y => move_distinct z hz _ _
  exact e.mono fun _ he _ ha _ hb => he ⟨_,ha⟩ ⟨_,hb⟩

lemma supported {X : Type} (w : FreeGroup X) : ∃ S : Set X, S.Finite ∧
    ∀ f : X → X, (∀ a ∈ S, f a = a) → FreeGroup.map f w = w := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅,Set.finite_empty,fun f _ => map_one _⟩
  | of a =>
    exact ⟨{a},Set.finite_singleton _,fun f hf =>
      by rw [FreeGroup.map.of,hf a (by simp)]⟩
  | inv_of _ ih =>
    obtain ⟨S,hS,h⟩ := ih
    exact ⟨S,hS,fun f hf => by rw [map_inv,h f hf]⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨S,hS,h⟩ := h₁
    obtain ⟨T,hT,k⟩ := h₂
    exact ⟨S ∪ T,hS.union hT,fun f hf => by rw [map_mul,h f (fun a ha => hf a (.inl ha)),
      k f (fun a ha => hf a (.inr ha))]⟩

def late (n : ℕ) : Regular (Y ⊕ Y) K →* Regular (Y ⊕ Y) K :=
  SemidirectProduct.map (FreeGroup.map (move z n)) (MonoidHom.id _) (by
    intro k; apply FreeGroup.ext_hom
    rintro ⟨a,x|x⟩ <;> simp only [MonoidHom.comp_apply,shift_apply,FreeGroup.map.of,
      move,MulEquiv.coe_toMonoidHom,MonoidHom.id_apply,mul_assoc])

include hz in
lemma late_separates [Nonempty Y] : separates (late (Y:=Y) z) := by
  rintro ⟨w,k⟩ h
  obtain ⟨S,hS,hw⟩ := supported w
  filter_upwards [move_inj z hz S hS] with n hn e
  have he : FreeGroup.map (move z n) w = 1 := congrArg SemidirectProduct.left e
  have hk : k = 1 := congrArg SemidirectProduct.right e
  let f := Function.invFunOn (move z n) S
  have hh := hw (f ∘ move z n) (fun _ ha => hn.leftInvOn_invFunOn ha)
  rw [← FreeGroup.map.comp,he,map_one] at hh
  exact h (SemidirectProduct.ext hh.symm hk)

end ProfiniteFibres.Tower
