module

public import Matrices.FrameRadius
public import Matrices.Successive
public import Matrices.FrameBounds

@[expose] public section


namespace Matrices.ReducedFrame

open Submodule Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}

/-- The defining sets for successive minima are nested and nonempty
at every index of an independent frame. -/
theorem successive_mono (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    {i j : Fin n} (hij : i ≤ j) :
    successive (span ℤ (Set.range v)) i.val ≤ successive (span ℤ (Set.range v)) j.val := by
  let L := span ℤ (Set.range v)
  let S := fun k : ℕ => {r : ℝ | 0 ≤ r ∧ k+1 ≤ finrank ℝ (span ℝ {x : E | x ∈ L ∧ ‖x‖ ≤ r})}
  have hj : (S j.val).Nonempty :=
    ⟨n * (2:ℝ)^n * 2^n * ‖w j‖, by positivity, h.large_span_rank hv j⟩
  apply le_csInf hj
  intro r hr
  exact csInf_le (show BddBelow (S i.val) from ⟨0,fun _ hx => hx.1⟩)
    ⟨hr.1, le_trans (Nat.succ_le_succ hij) hr.2⟩

/-- All reduced basis vectors are bounded by a dimension-dependent
multiple of the last successive minimum. -/
theorem norm_le_last (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v) (i : Fin n) :
    ‖v i‖ ≤ n * (2:ℝ)^n * (2^n * successive (span ℤ (Set.range v)) (n-1)) := by
  have hi := i.isLt
  let j : Fin n := ⟨n-1, by omega⟩
  have hij : i ≤ j := by change i.val ≤ n-1; omega
  have hm := (h.minima hv i).1.trans (h.successive_mono hv hij)
  rw [div_le_iff₀ (by positivity), mul_comm] at hm
  exact (h.norm_v_le i).trans (mul_le_mul_of_nonneg_left hm (by positivity))

/-- The fundamental rounding cell has covering radius O_n of the last minimum. -/
theorem cover_last {basis : Basis (Fin n) ℝ E} (h : ReducedFrame basis w u) (x : E) :
    ∃ z ∈ span ℤ (Set.range basis),
      ‖x - z‖ ≤ n * (n * (2:ℝ)^n * (2^n * successive (span ℤ (Set.range basis)) (n-1))) / 2 :=
  frame_radius_le basis (h.norm_le_last basis.linearIndependent) x

end Matrices.ReducedFrame
