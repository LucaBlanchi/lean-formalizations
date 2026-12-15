module

public import Matrices.GramAppend
public import Matrices.RationalHeightLower
public import Matrices.ProjectedHeight

@[expose] public section


namespace Matrices
open Matrix Module Submodule

variable {n : ℕ} (W : Submodule ℚ (Fin n → ℚ))

/-- The squared length of every projected integral vector is an integer
multiple of the reciprocal of the squared height. -/
theorem projectedLattice_sq_integer {y : (euclideanSpan W)ᗮ} (hy : y ∈ projectedLattice W) :
    ∃ d : ℤ, (rationalHeight W * ‖y‖)^2 = (d : ℝ) := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨v,w,u,h,hv,hs⟩ := euclideanSection_reduced W
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv
    ((Fintype.card_fin _).trans (euclideanSpan_finrank W).symm)
  have hb : ⇑b = v := by simp [b]
  let a := Sum.elim (fun i => (b i : EuclideanSpace ℝ (Fin n))) (fun _ : Unit => x)
  have ha (i) : a i ∈ euclideanIntegerLattice n := by
    cases i with
    | inl i =>
      change b i ∈ euclideanSection W
      rw [← hs,hb]
      exact subset_span (Set.mem_range_self i)
    | inr i => exact hx
  let t : Submodule ℚ (Fin n → ℚ) := ⊤
  let z := fun i => (⟨a i, by rw [show euclideanSpan t = ⊤ from euclideanSpan_top]; trivial⟩ :
    euclideanSpan t)
  obtain ⟨d,hd⟩ := integral_gram_det t (v := z) (fun i => ha i)
  change (gram ℝ a).det = (d : ℝ) at hd
  refine ⟨d,?_⟩
  change (rationalHeight W * ‖(euclideanSpan W)ᗮ.orthogonalProjectionOnto x‖)^2 = _
  rw [← hd, gram_append b x, hb, mul_pow, rationalHeight_sq_eq_gram W h hv rfl hs]

theorem projectedLattice_minimum {y : (euclideanSpan W)ᗮ} (hy : y ∈ projectedLattice W)
    (h0 : y ≠ 0) : (rationalHeight W)⁻¹ ≤ ‖y‖ := by
  obtain ⟨d,hd⟩ := projectedLattice_sq_integer W hy
  have hp := mul_pos (rationalHeight_pos W) (norm_pos_iff.mpr h0)
  have hpos : (0 : ℤ) < d := Int.cast_pos (R := ℝ) |>.mp (hd ▸ sq_pos_of_pos hp)
  rw [inv_le_iff_one_le_mul₀ (rationalHeight_pos W), mul_comm]
  apply le_of_sq_le_sq _ hp.le
  rw [hd,one_pow]
  exact_mod_cast (show (1 : ℤ) ≤ d from hpos)

end Matrices
