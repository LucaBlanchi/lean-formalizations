module

public import Proofs.FibreSum

public import Mathlib.Tactic.Group
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {Q K : Type} [Group Q] [Field K]

variable [Fintype Q]

def mean (K : Type) [Field K] (H : Subgroup Q) : End K (Q → K) where
  toFun f x := (Nat.card H : K)⁻¹ * ∑ h : H, f (x*h.val)
  map_add' f g := by ext; simp [sum_add_distrib,mul_add]
  map_smul' c f := by ext; simp [← mul_sum,mul_left_comm]

def Fixed (H : Subgroup Q) (f : Q → K) := ∀ x h, h ∈ H → f (x*h) = f x

theorem fixed_mean (H : Subgroup Q) (f : Q → K) : Fixed H (mean K H f) := by
  intro x h hh
  change _ * (∑ a : H, f (x*h*a.val)) = _ * (∑ a : H, f (x*a.val))
  rw [← Equiv.sum_comp (Equiv.mulLeft (⟨h,hh⟩ : H)) (fun a : H => f (x*a.val))]
  simp [mul_assoc]

omit [Field K] [Fintype Q] in
theorem fixed_mono {H D : Subgroup Q} {f : Q → K} (h : H ≤ D) (hf : Fixed D f) : Fixed H f :=
  fun x a ha => hf x a (h ha)

variable [NeZero (Nat.card Q : K)]

omit [Fintype Q] in
theorem card_not_zero (H : Subgroup Q) : (Nat.card H : K) ≠ 0 := by
  have h := NeZero.ne (Nat.card Q : K)
  rw [← H.card_mul_index,Nat.cast_mul] at h
  exact left_ne_zero_of_mul h

theorem mean_fixed {H : Subgroup Q} {f : Q → K} (h : Fixed H f) : mean K H f = f := by
  ext x
  have he (a : H) : f (x*a.val) = f x := h x _ a.property
  simp [mean,he,← Nat.card_eq_fintype_card,card_not_zero]

theorem mean_nested {H D : Subgroup Q} (h : H ≤ D) (f : Q → K) :
    mean K D (mean K H f) = mean K D f := by
  ext x
  have he (a : H) : ∑ b : D, f (x*b.val*a.val) = ∑ b : D, f (x*b.val) := by
    simpa [mul_assoc] using (Equiv.sum_comp (Equiv.mulRight (⟨a.val,h a.property⟩ : D))
      (fun b : D => f (x*b.val)))
  simp only [mean,LinearMap.coe_mk,AddHom.coe_mk,← mul_sum]
  rw [sum_comm]
  simp [he,← Nat.card_eq_fintype_card,card_not_zero]

theorem mean_range (H : Subgroup Q) : finrank K (mean K H).range = H.index := by
  let L : ((Q ⧸ H) → K) →ₗ[K] Q → K :=
    ⟨⟨fun f x => f x,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have hi : Function.Injective L := QuotientGroup.mk_surjective.injective_comp_right
  have hr : (mean K H).range = L.range := by
    ext f
    constructor
    · rintro ⟨g,rfl⟩
      choose a ha using (QuotientGroup.mk_surjective (s := H))
      refine ⟨mean K H g ∘ a,funext fun x => ?_⟩
      have hh := QuotientGroup.eq.mp (ha x)
      exact (fixed_mean H g _ _ hh).symm.trans (by simp)
    rintro ⟨g,rfl⟩
    exact ⟨L g,mean_fixed (fun x y hy => congrArg g (QuotientGroup.mk_mul_of_mem x hy))⟩
  let := Fintype.ofFinite (Q ⧸ H)
  rw [hr,LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Subgroup.index_eq_card,
    Nat.card_eq_fintype_card]

end PadicBetti.Single
