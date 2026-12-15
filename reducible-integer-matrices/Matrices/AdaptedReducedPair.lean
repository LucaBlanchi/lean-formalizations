module

public import Matrices.ChangedSectionLog
public import Matrices.ChangedProjectedLog

@[expose] public section


namespace Matrices
open Real Submodule Module

variable {n k l : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℚ (Fin n → ℚ))

theorem changedSection_finrank :
    finrank ℝ ((euclideanSpan W).map e.toLinearMap) = finrank ℚ W :=
  (e.submoduleMap (euclideanSpan W)).toLinearEquiv.finrank_eq.symm.trans (euclideanSpan_finrank W)

theorem changedProjected_finrank :
    finrank ℝ ((euclideanSpan W).map e.toLinearMap)ᗮ = n - finrank ℚ W := by
  have hd := ((euclideanSpan W).map e.toLinearMap).finrank_add_finrank_orthogonal
  rw [changedSection_finrank, finrank_euclideanSpace_fin] at hd
  omega

/-- Independent reductions of the section and the quotient, including empty blocks. -/
theorem adapted_reduced_pair (hk : finrank ℚ W = k) (hl : n - k = l) :
    ∃ (v w : Fin k → (euclideanSpan W).map e.toLinearMap) (u : Fin k → Fin k → ℝ)
      (v' w' : Fin l → ((euclideanSpan W).map e.toLinearMap)ᗮ) (u' : Fin l → Fin l → ℝ),
      ReducedFrame v w u ∧ LinearIndependent ℝ v ∧ span ℤ (Set.range v) = changedSection e W ∧
      ReducedFrame v' w' u' ∧ LinearIndependent ℝ v' ∧
        span ℤ (Set.range v') = changedProjectedLattice e W := by
  obtain ⟨v,w,u,h,hv,hs⟩ := exists_reduced_frame _ (changedSection_span e W)
    ((changedSection_finrank e W).trans hk)
  obtain ⟨v',w',u',h',hv',hs'⟩ := exists_reduced_frame _ (changedProjectedLattice_span e W)
    (show finrank ℝ ((euclideanSpan W).map e.toLinearMap)ᗮ = l by
      rw [changedProjected_finrank,hk,hl])
  exact ⟨v,w,u,v',w',u',h,hv,hs,h',hv',hs'⟩

theorem adapted_reduced_pair_log {C : ℝ} (hC : 1 ≤ C)
    (he : ‖e.toContinuousLinearMap‖ ≤ C) (hi : ‖e.symm.toContinuousLinearMap‖ ≤ C)
    (hk : finrank ℚ W = k) (hl : n - k = l) :
    ∃ (v w : Fin k → (euclideanSpan W).map e.toLinearMap) (u : Fin k → Fin k → ℝ)
      (v' w' : Fin l → ((euclideanSpan W).map e.toLinearMap)ᗮ) (u' : Fin l → Fin l → ℝ),
      ReducedFrame v w u ∧ LinearIndependent ℝ v ∧ span ℤ (Set.range v) = changedSection e W ∧
      ReducedFrame v' w' u' ∧ LinearIndependent ℝ v' ∧
      span ℤ (Set.range v') = changedProjectedLattice e W ∧
      (∀ i, |log ‖w i‖| ≤ k * log C + log (rationalHeight W) +
        k * (log C + ((k-1 : ℕ) : ℝ) * log 2)) ∧
      (∀ i, |log ‖w' i‖| ≤ l * log C +
        l * (log (rationalHeight W) + log C + ((l-1 : ℕ) : ℝ) * log 2)) := by
  obtain ⟨v,w,u,v',w',u',h,hv,hs,h',hv',hs'⟩ := adapted_reduced_pair e W hk hl
  refine ⟨v,w,u,v',w',u',h,hv,hs,h',hv',hs',?_,?_⟩
  · intro i
    cases k with
    | zero => exact Fin.elim0 i
    | succ k => simpa using changed_section_log_window e W hC he hi h hv hs i
  · intro i
    cases l with
    | zero => exact Fin.elim0 i
    | succ l => simpa using changed_projected_log_window e W hC he hi h' hv' hs' i

end Matrices
