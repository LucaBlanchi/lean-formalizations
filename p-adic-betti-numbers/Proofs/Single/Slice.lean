module

public import Proofs.Single.Average
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {Q K : Type} [Group Q] [Field K]

structure Slice (Q : Type) [Group Q] where
  fine : Subgroup Q
  coarse : Subgroup Q
  le : fine ≤ coarse

namespace Slice
variable [Fintype Q] (a : Slice Q)
def cut (K : Type) [Field K] (a : Slice Q) := mean K a.fine - mean K a.coarse

theorem cut_apply (f : Q → K) : cut K a f = mean K a.fine f - mean K a.coarse f := rfl

variable [NeZero (Nat.card Q : K)]

omit [NeZero (Nat.card Q : K)] in
theorem fine_fixed (f : Q → K) : Fixed a.fine (cut K a f) := by
  intro x y hy
  exact congrArg₂ (· - ·) (fixed_mean a.fine f x y hy) (fixed_mean a.coarse f x y (a.le hy))

theorem coarse_zero (f : Q → K) : mean K a.coarse (cut K a f) = 0 := by
  rw [cut_apply,map_sub,mean_nested a.le,mean_fixed (fixed_mean _ _),sub_self]

theorem cut_cut (f : Q → K) : cut K a (cut K a f) = cut K a f := by
  rw [cut_apply,mean_fixed (a.fine_fixed _),coarse_zero,sub_zero]

theorem cut_in (f : Q → K) (h : Fixed a.coarse f) : cut K a f = 0 := by
  rw [cut_apply,mean_fixed h,mean_fixed (fixed_mono a.le h),sub_self]

theorem rank (K : Type) [Field K] [NeZero (Nat.card Q : K)] (a : Slice Q) :
    finrank K (cut K a).range = a.fine.index - a.coarse.index := by
  let L : (mean K a.fine).range →ₗ[K] (Q → K) :=
    (mean K a.coarse).comp (mean K a.fine).range.subtype
  have he : L.range = (mean K a.coarse).range := by
    refine le_antisymm (fun _ ⟨x,h⟩ => ⟨x.val,h⟩) ?_
    rintro _ ⟨f,rfl⟩
    exact ⟨⟨_,LinearMap.mem_range_self _ f⟩,mean_nested a.le _⟩
  let G := (mean K a.fine).range.subtype.comp L.ker.subtype
  have hg : G.range = (cut K a).range := by
    ext f
    constructor
    · rintro ⟨⟨⟨_,⟨x,rfl⟩⟩,h⟩,rfl⟩
      change mean K a.coarse (mean K a.fine x) = 0 at h
      rw [mean_nested a.le] at h
      exact ⟨x,by rw [cut_apply,h,sub_zero]; rfl⟩
    rintro ⟨x,rfl⟩
    exact ⟨⟨⟨_,_,mean_fixed (a.fine_fixed x)⟩,a.coarse_zero x⟩,rfl⟩
  have hi : Function.Injective G := Subtype.val_injective.comp Subtype.val_injective
  have h := L.finrank_range_add_finrank_ker
  rw [he,mean_range,mean_range] at h
  rw [← hg,LinearMap.finrank_range_of_inj hi]
  omega

end Slice
end PadicBetti.Single
