module

public import Matrices.AdelicAdditiveBasisEquiv

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Set Filter Module
open scoped Classical Topology
noncomputable section

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]

theorem FiniteCompatible.extension_integral {f : K → E} (h : FiniteCompatible f)
    (hf : f 0 = 0) {x : FiniteAdd K} (hx : x ∈ (integralFiniteMap K).range) :
    h.extension x ∈ (integralFiniteMap E).range := by
  have hh : x - algebraMap K (FiniteAdd K) 0 ∈ finiteLevel K 1 :=
    mem_finiteLevel.mpr ⟨x,hx,by simp⟩
  have ht := finiteLevel_le 1 (h.congruent x 1 0 hh)
  simp only [hf,map_zero,sub_zero] at ht
  exact ht

theorem finiteExtensionMap_integral (K : Type*) [Field K] [NumberField K]
    {x : FiniteAdd ℚ} (hx : x ∈ (integralFiniteMap ℚ).range) :
    finiteExtensionMap K x ∈ (integralFiniteMap K).range :=
  (finiteExtension_compatible K).extension_integral (map_zero _) hx

theorem finiteCoordinates_integral {x : FiniteAdd K}
    (hx : x ∈ (integralFiniteMap K).range) (i : FiniteIndex K) :
    finiteCoordinates K x i ∈ (integralFiniteMap ℚ).range :=
  (finiteCoord_compatible K i).extension_integral (map_zero _) hx

theorem finiteBasisEquiv_integral (K : Type*) [Field K] [NumberField K]
    (u : FiniteIndex K → FiniteAdd ℚ) :
    finiteBasisEquiv K u ∈ (integralFiniteMap K).range ↔
      ∀ i, u i ∈ (integralFiniteMap ℚ).range := by
  constructor
  · intro hx i
    have hh := finiteCoordinates_integral hx i
    change (finiteBasisEquiv K).symm (finiteBasisEquiv K u) i ∈ _ at hh
    rwa [AddEquiv.symm_apply_apply] at hh
  · intro h
    rw [finiteBasisEquiv_apply]
    exact Subring.sum_mem _ (fun i _ => Subring.mul_mem _ (finiteExtensionMap_integral K (h i))
      ((additive_diagonal_integral (R:=𝓞 K) _).mpr (finiteIntegralBasis_mem K i)))

end
end Matrices
