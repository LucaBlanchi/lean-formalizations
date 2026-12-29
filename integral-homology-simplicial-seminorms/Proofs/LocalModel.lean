module

public import Proofs.Duplex
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace ZeroSeminorm.Digits

open Filter SemidirectProduct Multiplicative

variable {L : Type} [Group L]

/-- Every position of the bi-infinite word is periodic at some depth. -/
theorem local_period (b : ℤ) (hb : 5 ≤ b) (z t : ℕ → L) (a : ℤ) :
    ∃ n : ℕ, ∀ j, j ≡ a [ZMOD b^n] → letters b hb z t j = letters b hb z t a := by
  by_cases h : a%b = 3
  · have hh := local_period b hb (z ∘ Nat.succ) (t ∘ Nat.succ) (a/b)
    obtain ⟨n,hn⟩ := hh
    refine ⟨n+1,fun j hj => ?_⟩
    rw [pow_succ'] at hj
    have he : j%b = a%b := hj.of_dvd (dvd_mul_right _ _)
    have he' : j/b ≡ a/b [ZMOD b^n] := by
      apply Int.ModEq.mul_left_cancel' (show b ≠ 0 by omega)
      apply Int.ModEq.add_left_cancel (Int.ModEq.refl (a%b))
      conv => lhs;lhs;rw [←he]
      rwa [Int.emod_add_mul_ediv,Int.emod_add_mul_ediv]
    rw [letters.eq_1 b hb z t j,letters.eq_1 b hb z t a,he]
    simp [h,hn _ he']
  refine ⟨1,fun j hj => ?_⟩
  rw [pow_one] at hj
  change j%b=a%b at hj
  rw [letters.eq_1 b hb z t j,letters.eq_1 b hb z t a,hj]
  simp [h]
termination_by a.natAbs
decreasing_by
  have he := Int.emod_add_mul_ediv a b
  rw [h] at he
  by_cases hn : 0 ≤ a/b
  · have : a/b < a := by nlinarith
    omega
  · have : a < a/b := by nlinarith [show a/b ≤ -1 by omega]
    omega

theorem eventual_period (b : ℤ) (hb : 5 ≤ b) (z t : ℕ → L) (a : ℤ) :
    ∀ᶠ n : ℕ in atTop, ∀ j, j ≡ a [ZMOD b^n] → letters b hb z t j = letters b hb z t a := by
  obtain ⟨n,h⟩ := local_period b hb z t a
  exact (eventually_ge_atTop n).mono fun _ hm _ hj => h _ (hj.of_dvd (pow_dvd_pow _ hm))

theorem wrapped (b : ℤ) (hb : 5 ≤ b) (z t : ℕ → L) (a : ℤ) :
    ∀ᶠ n : ℕ in atTop, ∀ j, letters b hb z t ((j+a)%b^n) = letters b hb z t (j%b^n+a) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Set.Icc (min a 0) (max a 0),
      ∀ j, j ≡ k [ZMOD b^n] → letters b hb z t j = letters b hb z t k :=
    (eventually_all_finite (Set.finite_Icc _ _)).mpr (fun k _ => eventual_period _ _ _ _ k)
  filter_upwards [h] with n hn
  intro j
  have hp : 0 < b^n := pow_pos (by omega) _
  have hx := Int.emod_nonneg j hp.ne'
  have hy := Int.emod_lt_of_pos j hp
  have he : (j+a)%b^n ≡ j%b^n+a [ZMOD b^n] := by
    change ((j+a)%b^n)%b^n = (j%b^n+a)%b^n
    rw [Int.emod_emod,Int.emod_add_emod]
  by_cases h₁ : j%b^n+a < 0
  · exact hn _ (Set.mem_Icc.mpr ⟨by omega,by omega⟩) _ he
  by_cases h₂ : b^n ≤ j%b^n+a
  · have he' : j%b^n+a ≡ j%b^n+a-b^n [ZMOD b^n] := by
      simp [Int.ModEq]
    have hm : j%b^n+a-b^n ∈ Set.Icc (min a 0) (max a 0) := Set.mem_Icc.mpr ⟨by omega,by omega⟩
    exact (hn _ hm _ (he.trans he')).trans (hn _ hm _ he').symm
  have heq : (j+a)%b^n = (j%b^n+a)%b^n := by rw [Int.emod_add_emod]
  rw [heq,Int.emod_eq_of_lt (by omega) (by omega)]

structure Shadow (b : ℤ) (x : Wreath L) (X : ℕ → Wreath L) : Prop where
  fixed : ∀ m, (X m).right = x.right
  periodic : ∀ m j k, j ≡ k [ZMOD b^m] → (X m).left j = (X m).left k
  local_eq : ∀ a : ℤ, ∀ᶠ m : ℕ in atTop, ∀ j, (X m).left (j+a) = x.left (j%b^m+a)

variable {b : ℤ} {x y : Wreath L} {X Y : ℕ → Wreath L}

theorem Shadow.mul (hx : Shadow b x X) (hy : Shadow b y Y) :
    Shadow b (x*y) (fun m => X m * Y m) := by
  refine ⟨fun m => congrArg₂ (· * ·) (hx.fixed m) (hy.fixed m),?_,?_⟩
  · intro m j k h
    exact congrArg₂ (· * ·) (hx.periodic _ _ _ h) (hy.periodic _ _ _
      (h.sub (Int.ModEq.refl (X m).right.toAdd)))
  intro a
  filter_upwards [hx.local_eq a,hy.local_eq (a-x.right.toAdd)] with m h₁ h₂
  intro j
  change (X m).left (j+a) * (Y m).left (j+a-(X m).right.toAdd) =
    x.left (j%b^m+a) * y.left (j%b^m+a-x.right.toAdd)
  rw [h₁,hx.fixed,add_sub_assoc,add_sub_assoc,h₂]

theorem Shadow.inv (hx : Shadow b x X) : Shadow b x⁻¹ (fun m => (X m)⁻¹) := by
  refine ⟨fun m => congrArg Inv.inv (hx.fixed m),?_,?_⟩
  · intro m j k h
    exact congrArg Inv.inv (hx.periodic _ _ _ (h.sub (Int.ModEq.refl ((X m).right⁻¹).toAdd)))
  intro a
  filter_upwards [hx.local_eq (a-(x.right⁻¹).toAdd)] with m h
  intro j
  change ((X m).left (j+a-((X m).right⁻¹).toAdd))⁻¹ = (x.left (j%b^m+a-(x.right⁻¹).toAdd))⁻¹
  rw [hx.fixed,add_sub_assoc,add_sub_assoc,h]

theorem Shadow.unique (hx : Shadow b x X) (hy : Shadow b x Y) : ∀ᶠ m in atTop, X m = Y m := by
  filter_upwards [hx.local_eq 0,hy.local_eq 0] with m h₁ h₂
  exact SemidirectProduct.ext (funext (fun j => by simpa using (h₁ j).trans (h₂ j).symm))
    ((hx.fixed m).trans (hy.fixed m).symm)

theorem model_exists (hb : 5 ≤ b) (z t : ℕ → L) (h : x ∈ generated b hb z t) :
    ∃ X, Shadow b x X := by
  induction h using Subgroup.closure_induction with
  | one => exact ⟨fun _ => 1,fun _ => rfl,fun _ _ _ _ => rfl,fun _ => Eventually.of_forall fun _ _ => rfl⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨_,hx⟩ := hx
    obtain ⟨_,hy⟩ := hy
    exact ⟨_,hx.mul hy⟩
  | inv _ _ hx =>
    obtain ⟨_,hx⟩ := hx
    exact ⟨_,hx.inv⟩
  | mem g h =>
    rcases h with rfl|h
    · exact ⟨fun _ => inr (ofAdd 1),fun _ => rfl,fun _ _ _ _ => rfl,fun _ => Eventually.of_forall fun _ _ => rfl⟩
    rw [Set.mem_singleton_iff.mp h]
    exact ⟨fun m => inl (fun j => letters b hb z t (j%b^m)),fun _ => rfl,
      fun _ _ _ hj => congrArg (letters b hb z t) hj,wrapped _ _ _ _⟩

end ZeroSeminorm.Digits
