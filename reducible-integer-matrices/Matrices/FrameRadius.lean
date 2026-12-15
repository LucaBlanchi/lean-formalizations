module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Tactic.Ring

@[expose] public section


namespace Matrices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Round the real coordinates independently to get a nearby lattice point. -/
theorem frame_radius (v : Module.Basis (Fin n) ℝ E) (x : E) :
    ∃ z ∈ Submodule.span ℤ (Set.range v), ‖x - z‖ ≤ (∑ i, ‖v i‖) / 2 := by
  let c (i : Fin n) : ℤ := round (v.repr x i)
  refine ⟨∑ i, c i • v i, ?_, ?_⟩
  · exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  · have hrepr : x - ∑ i, c i • v i =
        ∑ i, (v.repr x i - (c i : ℝ)) • v i := by
      simp only [sub_smul, Finset.sum_sub_distrib, v.sum_repr, Int.cast_smul_eq_zsmul]
    rw [hrepr]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_sub_round _) (norm_nonneg _)).trans
      (le_of_eq (by ring))

theorem frame_radius_le (v : Module.Basis (Fin n) ℝ E) {M : ℝ} (h : ∀ i, ‖v i‖ ≤ M)
    (x : E) :
    ∃ z ∈ Submodule.span ℤ (Set.range v), ‖x - z‖ ≤ n * M / 2 := by
  obtain ⟨z, hz, hdist⟩ := frame_radius v x
  refine ⟨z, hz, hdist.trans (div_le_div_of_nonneg_right ?_ (by norm_num))⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

end Matrices
