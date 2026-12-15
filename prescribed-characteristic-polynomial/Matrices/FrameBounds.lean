module

public import Matrices.Frame
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices.ReducedFrame

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {v w : Fin n → E} {u : Fin n → Fin n → ℝ}

/-- Iterated comparison of Gram–Schmidt lengths along a reduced frame. -/
theorem norm_w_le (h : ReducedFrame v w u) {i j : Fin n} (hij : i ≤ j) :
    ‖w i‖ ≤ (2 : ℝ)^(j.val-i.val) * ‖w j‖ := by
  suffices aux : ∀ (d : ℕ) (k : Fin n), k.val = i.val + d →
      ‖w i‖ ≤ (2 : ℝ)^d * ‖w k‖ from aux _ j (by omega)
  intro d
  induction d with
  | zero =>
    intro k hk
    have he : k = i := Fin.ext (by omega)
    simp [he]
  | succ d ih =>
    intro k hk
    let l : Fin n := ⟨i.val + d, by omega⟩
    have hgap := h.gap l k (by change k.val = i.val + d + 1; omega)
    have hroot : 1 ≤ Real.sqrt 3 := by
      exact Real.one_le_sqrt.mpr (by norm_num)
    have hl : ‖w l‖ ≤ 2 * ‖w k‖ := by
      linarith [mul_le_mul_of_nonneg_right hroot (norm_nonneg (w l))]
    rw [pow_succ, mul_assoc]
    exact (ih l rfl).trans (mul_le_mul_of_nonneg_left hl (by positivity))

theorem norm_entry_le (h : ReducedFrame v w u) (i j : Fin n) :
    ‖u i j • w i‖ ≤ (2 : ℝ)^n * ‖w j‖ := by
  by_cases hij : i ≤ j
  · have hu : |u i j| ≤ 1 := by
      rcases hij.eq_or_lt with rfl | hlt
      · simp [h.diag]
      · linarith [h.upper i j hlt]
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans ((h.norm_w_le hij).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (norm_nonneg _)))
  · rw [h.lower i j (lt_of_not_ge hij), zero_smul, norm_zero]
    positivity

/-- Column lengths are controlled by the corresponding orthogonal lengths. -/
theorem norm_v_le (h : ReducedFrame v w u) (j : Fin n) :
    ‖v j‖ ≤ n * (2 : ℝ)^n * ‖w j‖ := by
  rw [h.repr j, mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.norm_entry_le i j)

end Matrices.ReducedFrame
