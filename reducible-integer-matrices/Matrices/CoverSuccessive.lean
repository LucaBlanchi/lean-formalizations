module

public import Matrices.CellRadius

@[expose] public section


namespace Matrices
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem span_of_cover (L : Submodule ℤ E) {R : ℝ} (hr : 0 < R)
    (hc : ∀ x : E, ∃ z ∈ L, ‖x - z‖ ≤ R) :
    span ℝ {x : E | x ∈ L ∧ ‖x‖ ≤ 3*R} = ⊤ := by
  let P := span ℝ {x : E | x ∈ L ∧ ‖x‖ ≤ 3*R}
  have hh : Pᗮ = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    by_contra hn
    have hp := norm_pos_iff.mpr (show x ≠ 0 from hn)
    let y := (2*R/‖x‖) • x
    have hy : ‖y‖ = 2*R := by
      unfold y; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ hp.ne']
    obtain ⟨z,hz,h⟩ := hc y
    have hz' : z ∈ P := by
      apply subset_span
      exact ⟨hz,by have hh := norm_sub_le y (y-z); rw [sub_sub_cancel] at hh; linarith⟩
    have he : inner ℝ z y = 0 := (Pᗮ.smul_mem (2*R/‖x‖) hx) _ hz'
    have h' := norm_sub_sq_real z y
    rw [he,norm_sub_rev,hy] at h'
    nlinarith [norm_nonneg (y-z),sq_nonneg ‖z‖]
  exact (Submodule.orthogonal_eq_bot_iff.mp hh)

theorem successive_of_cover (L : Submodule ℤ E) {R : ℝ} (hr : 0 < R)
    (hc : ∀ x : E, ∃ z ∈ L, ‖x - z‖ ≤ R) (hd : 0 < finrank ℝ E) :
    successive L (finrank ℝ E-1) ≤ 3*R := by
  unfold successive
  refine csInf_le ⟨0,fun _ h => h.1⟩ ⟨by positivity,?_⟩
  rw [span_of_cover L hr hc,finrank_top]
  omega

end Matrices
