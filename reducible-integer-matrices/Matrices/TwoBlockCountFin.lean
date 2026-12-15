module

public import Matrices.QRDomain
public import Matrices.TwoBlockReductionPullback
public import Matrices.TwoBlockSummedAverage

@[expose] public section


namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section
variable {k l : ℕ}

def twoBlockCountFin (k l : ℕ) (L : ℝ) (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  twoBlockCount L (A.submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv)

theorem measurable_twoBlockCountFin (k l : ℕ) (L : ℝ) :
    Measurable (twoBlockCountFin k l L) :=
  (measurable_twoBlockCount L).comp (.of_eval_matrix _ fun _ _ => Matrix.measurable_apply)

theorem twoBlockCountFin_left_orthogonal (L : ℝ)
    {U : Matrix (Fin (k+l)) (Fin (k+l)) ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :
    twoBlockCountFin k l L (U * A) = twoBlockCountFin k l L A := by
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  have he : (U.submatrix e e)ᵀ * U.submatrix e e = 1 := by
    change Uᵀ.submatrix e e * U.submatrix e e = 1
    rw [submatrix_mul_equiv, hU, submatrix_one_equiv]
  unfold twoBlockCountFin twoBlockCount
  rw [← submatrix_mul_equiv _ _ _ e]
  apply tsum_congr
  intro B
  apply tsum_congr
  intro C
  unfold twoBlockTerm
  split_ifs
  · exact conjugateCount_left_orthogonal _ _ _ he
  · rfl

theorem twoBlockCountFin_block (L : ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (Y : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ) :
    twoBlockCountFin k l L (twoBlockFin R Y S) = twoBlockCount L (fromBlocks R Y 0 S) := by
  simp [twoBlockCountFin, twoBlockFin, submatrix_submatrix]

def twoBlockSlice (k l : ℕ) (L D H : ℝ) (t : Fin (k+l) → ℝ) (u : UpperPair (k+l) → ℝ) :=
  (twoBlockReductionDomain k l L D).indicator (twoBlockCountFin k l H)
    (diagonal (exp ∘ t) * unitUpper u)

theorem measurable_twoBlockSlice (k l : ℕ) (L D H : ℝ) (t : Fin (k+l) → ℝ) :
    Measurable (twoBlockSlice k l L D H t) := by
  have hu : Measurable (unitUpper (n := k+l)) := by
    apply Measurable.of_eval_matrix
    intro i j
    change Measurable fun u => qrEntry (fun _ => 1) u i j
    unfold qrEntry
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
    · exact measurable_const
  exact ((measurable_twoBlockCountFin k l H).indicator
    (twoBlockReductionDomain_measurable k l L D)).comp (measurable_rect_mul measurable_const hu)

def twoBlockDensity (t : Fin (k+l) → ℝ) :=
  ENNReal.ofReal ((∏ i, exp (t i)) ^ (k+l) * ∏ i, ∏ j with i < j, exp (t i) / exp (t j))

theorem twoBlockCountFin_qr (k l : ℕ) (L D H : ℝ) :
    (∫⁻ A in qrUpper ⁻¹' twoBlockReductionDomain k l L D,
      twoBlockCountFin k l H A ∂matrixVolume (Fin (k+l)) (Fin (k+l))) =
    qrSphereMass (k+l) * ∫⁻ t, twoBlockDensity (k := k) (l := l) t *
      ∫⁻ u, twoBlockSlice k l L D H t u := by
  let S := twoBlockReductionDomain k l L D
  have hs : MeasurableSet S := twoBlockReductionDomain_measurable k l L D
  rw [← lintegral_indicator (hs.preimage measurable_qrUpper)]
  rw [matrix_qr_integral ((measurable_twoBlockCountFin k l H).indicator (hs.preimage measurable_qrUpper))]
  · congr 1
    apply lintegral_congr
    intro t
    congr 1
    apply lintegral_congr
    intro u
    unfold twoBlockSlice
    let A := diagonal (exp ∘ t) * unitUpper u
    have h : A ∈ qrUpper ⁻¹' S ↔ A ∈ S := by
      change qrUpper A ∈ S ↔ A ∈ S
      rw [qrUpper_triangular]
    by_cases ha : A ∈ S
    · rw [Set.indicator_of_mem (h.mpr ha), Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem (mt h.mp ha), Set.indicator_of_notMem ha]
  · intro U hU A
    have hu := (mem_orthogonalGroup_iff' (Fin (k+l)) ℝ).mp hU
    have h : U * A ∈ qrUpper ⁻¹' S ↔ A ∈ qrUpper ⁻¹' S := by
      change qrUpper (U * A) ∈ S ↔ qrUpper A ∈ S
      rw [qrUpper_left_orthogonal A hu]
    by_cases ha : A ∈ qrUpper ⁻¹' S
    · rw [Set.indicator_of_mem (h.mpr ha), Set.indicator_of_mem ha,
        twoBlockCountFin_left_orthogonal H hu]
    · rw [Set.indicator_of_notMem (mt h.mp ha), Set.indicator_of_notMem ha]

end
end Matrices
