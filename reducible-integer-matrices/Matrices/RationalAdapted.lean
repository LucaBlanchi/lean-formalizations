module

public import Matrices.PrimitiveQuotient
public import Matrices.RationalSectionSpan
public import Matrices.SplitBasis
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section


/-! A unimodular basis adapted to a rational subspace. -/
namespace Matrices
open Module Submodule
noncomputable section

variable {ι : Type*} [Fintype ι] (P : Submodule ℚ (ι → ℚ))

theorem rationalSection_basis_span {α : Type*} (b : Basis α ℤ (rationalSection P)) :
    span ℚ (Set.range fun i => castRatVec ι (b i)) = P := by
  let V := span ℚ (Set.range fun i => castRatVec ι (b i))
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact (b i).property
  · have hin : (⊤ : Submodule ℤ (rationalSection P)) ≤
        (V.restrictScalars ℤ).comap ((castRatVec ι).comp (rationalSection P).subtype) := by
      rw [← b.span_eq]
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact subset_span (Set.mem_range_self i)
    conv_lhs => rw [← rationalSection_span P]
    apply span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact hin (show (⟨z,hz⟩ : rationalSection P) ∈ (⊤ : Submodule ℤ (rationalSection P)) from trivial)

local instance rationalAdaptedQuotientFree : Free ℤ ((ι → ℤ) ⧸ rationalSection P) :=
  latticeSection_quotient_free (castRatVec ι) P

abbrev SectionIndex := Fin (finrank ℤ (rationalSection P))
abbrev QuotientIndex := Fin (finrank ℤ ((ι → ℤ) ⧸ rationalSection P))

def rationalQuotientBasis : Basis (QuotientIndex P) ℤ ((ι → ℤ) ⧸ rationalSection P) :=
  finBasis ℤ _

def rationalAdapted : Basis (SectionIndex P ⊕ QuotientIndex P) ℤ (ι → ℤ) :=
  splitBasis (rationalSection P) (finBasis ℤ _) (rationalQuotientBasis P)

theorem rationalAdapted_inl (i : SectionIndex P) :
    rationalAdapted P (.inl i) = (finBasis ℤ (rationalSection P) i : ι → ℤ) :=
  splitBasis_inl _ _ _ i

theorem rationalAdapted_mem (i : SectionIndex P) :
    castRatVec ι (rationalAdapted P (.inl i)) ∈ P := by
  rw [rationalAdapted_inl]
  exact (finBasis ℤ (rationalSection P) i).property

theorem rationalAdapted_span :
    span ℚ (Set.range fun i => castRatVec ι (rationalAdapted P (.inl i))) = P := by
  simp only [rationalAdapted_inl]
  exact rationalSection_basis_span P _

theorem rationalAdapted_quotient (j : QuotientIndex P) :
    (rationalSection P).mkQ (rationalAdapted P (.inr j)) =
      rationalQuotientBasis P j :=
  mkQ_splitBasis_inr _ _ _ j

end
end Matrices
