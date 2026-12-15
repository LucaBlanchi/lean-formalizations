module

public import Matrices.FrameMinima
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section


namespace Matrices
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}

/-- Zero-based index, so index zero gives the shortest nonzero length. -/
noncomputable def successive (L : Submodule ℤ E) (i : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ i+1 ≤ finrank ℝ (span ℝ {x : E | x ∈ L ∧ ‖x‖ ≤ r})}

theorem ReducedFrame.minima (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (j : Fin n) :
    ‖w j‖ / 2^n ≤ successive (span ℤ (Set.range v)) j.val ∧
    successive (span ℤ (Set.range v)) j.val ≤ n * (2:ℝ)^n * 2^n * ‖w j‖ := by
  let L := span ℤ (Set.range v)
  let S := {r : ℝ | 0 ≤ r ∧ j.val+1 ≤ finrank ℝ (span ℝ {x : E | x ∈ L ∧ ‖x‖ ≤ r})}
  have hi : n * (2:ℝ)^n * 2^n * ‖w j‖ ∈ S := ⟨by positivity, h.large_span_rank hv j⟩
  refine ⟨le_csInf (show S.Nonempty from ⟨_,hi⟩) ?_,
    csInf_le (show BddBelow S from ⟨0,fun _ hr => hr.1⟩) hi⟩
  intro r hr
  by_contra! hlt
  rw [lt_div_iff₀ (by positivity), mul_comm] at hlt
  have he := h.small_span_rank j
  apply Nat.not_succ_le_self j.val
  refine hr.2.trans ((Submodule.finrank_mono (span_mono ?_)).trans he)
  intro x hx
  exact ⟨hx.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2 (by positivity)) hlt⟩
end Matrices
