module

public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.Normed.Group.SeparationQuotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Quotient

@[expose] public section

namespace ZeroSeminorm

noncomputable section

universe u

/-- A finite-dimensional subspace admits a continuous projection even
when the ambient seminorm does not separate points. -/
theorem projection {G : Type u} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    (W : Submodule ℝ G) [FiniteDimensional ℝ W] :
    ∃ Q : G →L[ℝ] W, ∀ w : W, Q w.val = w := by
  let q := SeparationQuotient.mkCLM ℝ W
  obtain ⟨g,hg⟩ := q.exist_extension_of_finiteDimensional_range
  obtain ⟨r,hr⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  obtain ⟨s,hs⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr SeparationQuotient.surjective_mk)
  let Q : G →ₗ[ℝ] W := r + s.comp (g.toLinearMap - q.toLinearMap.comp r)
  have he (x : G) : q (Q x) = g x := by
    change q (r x + s (g x - q (r x))) = g x
    have h : q (s (g x - q (r x))) = g x - q (r x) := LinearMap.congr_fun hs _
    rw [map_add, h, add_sub_cancel]
  have hb (x : G) : ‖Q x‖ ≤ ‖g‖ * ‖x‖ := by
    rw [← SeparationQuotient.norm_mk (Q x)]
    change ‖q (Q x)‖ ≤ _
    rw [he]
    exact g.le_opNorm x
  refine ⟨Q.mkContinuous ‖g‖ hb,?_⟩
  intro w
  have hw : r w.val = w := LinearMap.congr_fun hr w
  have hw' : q w = g w.val := DFunLike.congr_fun hg w
  change r w.val + s (g w.val - q (r w.val)) = w
  rw [hw, hw', sub_self, map_zero, add_zero]

end
end ZeroSeminorm
