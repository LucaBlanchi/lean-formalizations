module

public import Matrices.FlagShift
public import Matrices.BlockMeasurable

@[expose] public section


namespace Matrices

variable {r : ℕ} {m : Fin r → ℕ} (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)

theorem measurable_blockShear : Measurable (blockShear (m := m)) := by
  refine .of_eval fun i => .of_eval fun j => ?_
  by_cases h : i < j
  · simp only [blockShear_upper _ i j h]
    exact (measurable_pi_apply (⟨(i,j),h⟩ : UpperPair r)).fst
  · simp only [blockShear, dite_eq_right h]
    exact measurable_const

theorem measurable_blockEntries : Measurable (blockEntries B) := by
  refine .of_eval fun i => .of_eval fun j => ?_
  by_cases h : i < j
  · apply Measurable.of_eval_matrix
    intro a b
    simp only [blockEntries_upper _ _ i j h, Matrix.map_apply]
    exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (measurable_pi_apply (⟨(i,j),h⟩ : UpperPair r)).snd.eval_matrix
  · simp only [blockEntries, dite_eq_right h]
    exact measurable_const

theorem measurable_flagConjugate : Measurable (flagConjugate B) := by
  exact measurable_blockConjugation measurable_blockShear (measurable_blockEntries B)

theorem measurable_flagShift (j : UpperPair r) : Measurable (fun x => flagShift B x j) :=
  measurable_blockShift measurable_blockShear (measurable_blockEntries B)
    (measurable_flagConjugate B) j.val.1 j.val.2

end Matrices
