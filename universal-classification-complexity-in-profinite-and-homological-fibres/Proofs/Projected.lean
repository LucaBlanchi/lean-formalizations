module

public import Proofs.KernelLattice

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B M : Type} [CommGroup A] [Group B] [AddCommGroup M]
  {α : B →* MulAut A} (U : Subgroup (Ext α))

variable [U.FiniteIndex] [IsMulTorsionFree A] {j : RankFour →* A} (h : Localized j)
  [Module.Injective ℤ M] {w : B} (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2)

include h hw ha
theorem all_projections [Module ℚ M] : OrdinaryComparison (forget U) M := by
  let z : U := ⟨inr w ^ scale U,U.normalCore_le (U.normalCore.pow_index_mem _)⟩
  have he : z.val.right = w^scale U := by
    change rightHom (inr w ^ scale U : Ext α) = _
    rw [map_pow,rightHom_inr]
  apply rational h _ (toLattice_inj U) (down U).rangeRestrict_surjective z _
    (one_lt_pow₀ (show 1 < (2:ℕ) by decide) (scale_ne U))
  · apply conjugate U
    intro a; rw [he,map_pow,pow_apply ha]
  intro a
  apply Subtype.ext
  change z.val.right * a.val = a.val * z.val.right
  rw [he]; exact (hw _).pow_left _

theorem full_scalar (hw' : w ∈ (down U).range) : OrdinaryComparison (forget U) M := by
  obtain ⟨z,hz⟩ := hw'
  rw [down_at] at hz
  apply localized h _ (toLattice_inj U) (down U).rangeRestrict_surjective z _ _ (stable U h)
  · intro a
    apply Subtype.ext
    change z.val.right * a.val = a.val * z.val.right
    rw [hz]; exact hw _
  apply conjugate U
  rw [hz]; exact ha

end ProfiniteFibres.Ordinary
