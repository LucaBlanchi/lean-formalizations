module

public import Matrices.FlagAdaptedBasis
public import Matrices.RationalSectionSpan
public import Matrices.PrimitiveQuotient

@[expose] public section


/-! Integral bases adapted simultaneously to every term of a rational flag. -/
namespace Matrices
open Module Submodule

variable {ι : Type*} [Fintype ι]

theorem rationalSection_span_of_generators {P : Submodule ℚ (ι → ℚ)}
    {s : Set (ι → ℤ)} (hs : span ℤ s = rationalSection P) :
    span ℚ (castRatVec ι '' s) = P := by
  let V := span ℚ (castRatVec ι '' s)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    rw [SetLike.mem_coe, ← mem_rationalSection, ← hs]
    exact subset_span hz
  · have hin : rationalSection P ≤ (V.restrictScalars ℤ).comap (castRatVec ι) := by
      rw [← hs]
      exact span_le.mpr fun z hz => subset_span ⟨z,hz,rfl⟩
    conv_lhs => rw [← rationalSection_span P]
    apply span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact hin hz

theorem rational_flag_basis {r : ℕ} (P : Fin (r+1) → Submodule ℚ (ι → ℚ))
    (hP : Monotone P) (h0 : P 0 = ⊥) (ht : P (Fin.last r) = ⊤) :
    ∃ (α : Type) (_ : Fintype α) (b : Basis α ℤ (ι → ℤ)) (level : α → Fin r),
      ∀ i : Fin (r+1), span ℚ ((castRatVec ι ∘ b) '' {j | (level j).val < i.val}) = P i := by
  let L := fun i => rationalSection (P i)
  have hL : Monotone L := fun _ _ hij _ hx => hP hij hx
  have hbot : L 0 = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    have hz' : castRatVec ι z ∈ P 0 := hz
    rw [h0, Submodule.mem_bot] at hz'
    exact (Submodule.mem_bot ℤ).mpr (castRatVec_injective (hz'.trans (map_zero _).symm))
  have htop : L (Fin.last r) = ⊤ := by
    apply top_unique
    intro z _
    change castRatVec ι z ∈ P (Fin.last r)
    rw [ht]
    exact mem_top
  have hf (i) : Free ℤ ((ι → ℤ) ⧸ L i) := latticeSection_quotient_free (castRatVec ι) (P i)
  obtain ⟨α,hα,b,level,hb⟩ := flag_adapted_basis L hL hbot htop hf
  refine ⟨α,hα,b,level,fun i => ?_⟩
  rw [Set.image_comp]
  exact rationalSection_span_of_generators (hb i)

end Matrices
