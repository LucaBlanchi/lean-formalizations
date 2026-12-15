module

public import Matrices.Frame
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section


/-! Extend a reduced frame on a projected lattice by one orthogonal direction. -/
namespace Matrices

open Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

theorem extend_frame {x : E} (hx : x ≠ 0)
    {v w : Fin n → (ℝ ∙ x)ᗮ} {u : Fin n → Fin n → ℝ} (h : ReducedFrame v w u)
    {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1 / 2)
    {y : Fin n → E} (hy : ∀ i, y i = (v i : E) + t i • x)
    (hgap : ∀ i : Fin n, i.val = 0 → Real.sqrt 3 / 2 * ‖x‖ ≤ ‖w i‖) :
    ReducedFrame (Fin.cons x y) (Fin.cons x (fun i => (w i : E))) (extendU u t) where
  nz := by
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i =>
      simp only [Fin.cons_succ]
      exact fun he => h.nz i (Subtype.ext he)
  orth := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero, Fin.cons_succ] at *
    · exact (hij rfl).elim
    · exact mem_orthogonal_singleton_iff_inner_right.mp (w _).property
    · exact mem_orthogonal_singleton_iff_inner_left.mp (w _).property
    · exact h.orth _ _ (fun he => hij (congrArg Fin.succ he))
  diag := by
    intro i
    cases i using Fin.cases <;> simp [extendU, h.diag]
  lower := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [extendU] at *
    exact h.lower _ _ hij
  upper := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [extendU] at *
    · exact ht _
    · simpa using h.upper _ _ hij
  repr := by
    intro j
    rw [Fin.sum_univ_succ]
    cases j using Fin.cases with
    | zero => simp [extendU]
    | succ j =>
      simp only [Fin.cons_succ, Fin.cons_zero, extendU, hy, h.repr, Submodule.coe_sum,
        Submodule.coe_smul_of_tower]
      exact add_comm _ _
  gap := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Fin.val_succ] at *
    · exact hgap _ hij
    · exact h.gap _ _ hij

end Matrices
