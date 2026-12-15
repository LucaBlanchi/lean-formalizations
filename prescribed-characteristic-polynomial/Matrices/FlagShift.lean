module

public import Matrices.FlagVariables
public import Matrices.BlockTriangular
public import Matrices.Sylvester

@[expose] public section


namespace Matrices

variable {r : ℕ} {m : Fin r → ℕ} (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
    (x : FlagVariables m)

/-- The entries after conjugation by the upper unitriangular shear. -/
noncomputable def flagConjugate : BlockFamily m ℝ :=
  blockMul (blockMul (blockShear x) (blockEntries B x))
    (unpackBlock ((flattenBlock (blockShear x))⁻¹))

theorem flagConjugate_spec :
    (∀ i j, j < i → flagConjugate B x i j = 0) ∧
    BlockRecurs (blockShear x) (blockEntries B x) (flagConjugate B x) := by
  obtain ⟨V, N, hr, _, hN, hz, hd, hu⟩ :=
    block_conjugation (blockShear_zero x) (blockShear_diag x) (blockEntries_zero B x)
  have he : flattenBlock (blockShear x) * flattenBlock V = 1 := by
    rw [← flattenBlock_mul, hr]
    rfl
  have hn : flagConjugate B x = N := by
    unfold flagConjugate
    rw [Matrix.inv_eq_right_inv he, hN]
    rfl
  rw [hn]
  exact ⟨hz, hd, hu⟩

theorem flagConjugate_recurs :
    BlockRecurs (blockShear x) (blockEntries B x) (flagConjugate B x) :=
  (flagConjugate_spec B x).2

@[simp] theorem flagConjugate_diag (i : Fin r) : flagConjugate B x i i = B i :=
  ((flagConjugate_recurs B x).diag i).trans (blockEntries_diag B x i)

noncomputable def flagShift (j : UpperPair r) :=
  blockShift (blockShear x) (blockEntries B x) (flagConjugate B x) j.val.1 j.val.2

theorem flagShift_update (a : UpperPair r) (y : FlagBlock m a) (j : UpperPair r)
    (h : separation j ≤ separation a) :
    flagShift B (Function.update x a y) j = flagShift B x j :=
  (flagConjugate_recurs B _).shift_congr (flagConjugate_recurs B x)
    (agreeBelow_update B x a y h)

theorem flagConjugate_upper (j : UpperPair r) :
    flagConjugate B x j.val.1 j.val.2 =
      (x j).2.map (Int.cast : ℤ → ℝ) +
        sylvester (B j.val.1) (B j.val.2) (x j).1 + flagShift B x j := by
  rw [(flagConjugate_recurs B x).upper _ _ j.property,
    blockEntries_upper _ _ _ _ j.property, blockShear_upper _ _ _ j.property,
    blockEntries_diag, blockEntries_diag, add_sub_assoc]
  rfl

end Matrices
