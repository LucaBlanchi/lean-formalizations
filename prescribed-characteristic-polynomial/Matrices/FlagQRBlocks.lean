module

public import Matrices.FlagQRChart

@[expose] public section


namespace Matrices
open Matrix Real
noncomputable section

variable {r : ℕ} {m : Fin r → ℕ}

theorem flattenBlock_left (R : FlagDiagonal m ℝ) (A : BlockMat m ℝ) :
    blockDiagonal' R * flattenBlock A = flattenBlock (m := m) (fun i j => R i * A i j) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [flattenBlock,Matrix.mul_apply]
  · intro l _ hl
    simp [blockDiagonal'_apply_ne R _ _ hl.symm]

theorem flattenBlock_right (S : FlagDiagonal m ℝ) (A : BlockMat m ℝ) :
    flattenBlock A * blockDiagonal' S = flattenBlock (m := m) (fun i j => A i j * S j) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [flattenBlock,Matrix.mul_apply]
  · intro l _ hl
    simp [blockDiagonal'_apply_ne S _ _ hl]

theorem flagQRChart_blocks (t : ∀ i, Fin (m i) → ℝ) (u : FlagInternal m)
    (x : FlagShears m) (z : ∀ a, UpperEntries m ℤ a) :
    (flagQRChart m (t,u,x)).submatrix (orderedBlockIndex m) (orderedBlockIndex m) =
      blockDiagonal' (flagNumericR (m := m) t u) *
        flattenBlock (blockShear (m := m) (fun p => (x p,z p))) := by
  rw [flattenBlock_left]
  ext ⟨i,a⟩ ⟨j,b⟩
  let e := orderedBlockIndex m
  let w := flagJoinUpper m (u,flagUnitX m u x)
  change (diagonal (exp ∘ flagLogsJoin m t) * unitUpper w) (e ⟨i,a⟩) (e ⟨j,b⟩) =
    (flagNumericR (m := m) t u i * blockShear (m := m) (fun p => (x p,z p)) i j) a b
  rw [diagonal_mul, Function.comp_apply, flagLogsJoin_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h := orderedBlockIndex_between m hij a b
    rw [blockShear_upper _ _ _ hij, flagNumericR, Matrix.mul_assoc, diagonal_mul]
    change exp (t i a) * qrEntry (fun _ => 1) w (e ⟨i,a⟩) (e ⟨j,b⟩) = _
    rw [qrEntry, dite_eq_left h]
    exact congrArg (fun q => exp (t i a) * q)
      (flagJoinUpper_apply m u (flagUnitX m u x) (.inr ⟨⟨(i,j),hij⟩,a,b⟩))
  · rw [blockShear_diag, Matrix.mul_one, flagNumericR, diagonal_mul]
    congr 1
    change qrEntry (fun _ => 1) w (e ⟨i,a⟩) (e ⟨i,b⟩) = qrEntry (fun _ => 1) (u i) a b
    by_cases hab : a < b
    · have h := orderedBlockIndex_within m hab
      rw [qrEntry, qrEntry, dite_eq_left h,dite_eq_left hab]
      exact flagJoinUpper_apply m u (flagUnitX m u x) (.inl ⟨i,⟨(a,b),hab⟩⟩)
    · rcases (le_of_not_gt hab).eq_or_lt with rfl | h
      · simp [qrEntry]
      · have ht := orderedBlockIndex_within m h
        simp [qrEntry,e,ht.not_gt,ht.ne',h.ne',hab]
  · have ht := orderedBlockIndex_between m hij b a
    rw [blockShear_zero _ _ _ hij, Matrix.mul_zero]
    simp [unitUpper,qrEntry,e,ht.not_gt,ht.ne']

theorem flagQRChart_transport (t : ∀ i, Fin (m i) → ℝ) (u : FlagInternal m)
    (x : FlagShears m) (z : ∀ a, UpperEntries m ℤ a) (B : FlagDiagonal m ℝ) :
    let H := (flagQRChart m (t,u,x)).submatrix (orderedBlockIndex m) (orderedBlockIndex m)
    let R := flagNumericR (m := m) t u
    let p : FlagVariables m := fun a => (x a,z a)
    H * flattenBlock (blockEntries B p) * H⁻¹ =
      flattenBlock (flagTransport B R (fun i => (R i)⁻¹) p) := by
  intro H R p
  have he : (blockDiagonal' R)⁻¹ = blockDiagonal' (fun i => (R i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← blockDiagonal'_mul]
    have hr (i) : R i * (R i)⁻¹ = 1 := by
      apply mul_nonsing_inv
      rw [isUnit_iff_ne_zero, show (R i).det = exp (∑ j, t i j) from logUnitUpper_det _ _]
      exact exp_ne_zero _
    simp_rw [hr]
    exact blockDiagonal'_one
  have hH : H = blockDiagonal' R * flattenBlock (blockShear p) :=
    flagQRChart_blocks t u x z
  have hf : flattenBlock (flagConjugate B p) = flattenBlock (blockShear p) *
      flattenBlock (blockEntries B p) * (flattenBlock (blockShear p))⁻¹ := by
    unfold flagConjugate
    rw [flattenBlock_mul,flattenBlock_mul]
    rfl
  have hb : flattenBlock (flagTransport B R (fun i => (R i)⁻¹) p) =
      blockDiagonal' R * flattenBlock (flagConjugate B p) * blockDiagonal' (fun i => (R i)⁻¹) := by
    rw [flattenBlock_left,flattenBlock_right]
    rfl
  rw [hb,hf,hH, Matrix.mul_inv_rev, he]
  simp only [Matrix.mul_assoc]

end
end Matrices
