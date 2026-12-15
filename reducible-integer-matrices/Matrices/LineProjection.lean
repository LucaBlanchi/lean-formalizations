module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section


namespace Matrices
open Submodule

/-- Explicit projection onto a real line, including the normalization used for lattice spacing. -/
theorem line_starProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (hv : v ≠ 0) (x : E) :
    (span ℝ ({v} : Set E)).starProjection x = (inner ℝ v x/‖v‖^2) • v := by
  have hn : ‖v‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · exact mem_span_singleton.mpr ⟨_,rfl⟩
  · intro w hw
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
    rw [real_inner_smul_right,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      real_inner_comm x v,div_mul_cancel₀ _ hn,sub_self,mul_zero]

end Matrices
