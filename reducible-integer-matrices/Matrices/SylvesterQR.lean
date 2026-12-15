module

public import Matrices.SylvesterCount
public import Matrices.TwoBlockIntegralUpper

@[expose] public section


namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section
variable {k l : ℕ}

def lowOrderCountFin (k l : ℕ) (J L : ℝ) (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  lowOrderCount J L (A.submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv)

theorem measurable_lowOrderCountFin (k l : ℕ) (J L : ℝ) :
    Measurable (lowOrderCountFin k l J L) :=
  (measurable_lowOrderCount J L).comp (.of_eval_matrix _ fun _ _ => Matrix.measurable_apply)

theorem lowOrderCountFin_left_orthogonal (J L : ℝ)
    {U : Matrix (Fin (k+l)) (Fin (k+l)) ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :
    lowOrderCountFin k l J L (U * A) = lowOrderCountFin k l J L A := by
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  have he : (U.submatrix e e)ᵀ * U.submatrix e e = 1 := by
    change Uᵀ.submatrix e e * U.submatrix e e = 1
    rw [submatrix_mul_equiv, hU, submatrix_one_equiv]
  unfold lowOrderCountFin lowOrderCount
  rw [← submatrix_mul_equiv _ _ _ e]
  exact conjugateCount_left_orthogonal _ _ _ he

theorem lowOrderCountFin_block (J L : ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (Y : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ) :
    lowOrderCountFin k l J L (twoBlockFin R Y S) = lowOrderCount J L (fromBlocks R Y 0 S) := by
  simp [lowOrderCountFin, twoBlockFin, submatrix_submatrix]

def lowOrderSlice (k l : ℕ) (J L D H : ℝ) (t : Fin (k+l) → ℝ) (u : UpperPair (k+l) → ℝ) :=
  (twoBlockReductionDomain k l L D).indicator (lowOrderCountFin k l J H)
    (diagonal (exp ∘ t) * unitUpper u)

theorem measurable_lowOrderSlice (k l : ℕ) (J L D H : ℝ) (t : Fin (k+l) → ℝ) :
    Measurable (lowOrderSlice k l J L D H t) := by
  have hu : Measurable (unitUpper (n := k+l)) := by
    apply Measurable.of_eval_matrix
    intro i j
    change Measurable fun u => qrEntry (fun _ => 1) u i j
    unfold qrEntry
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
    · exact measurable_const
  exact ((measurable_lowOrderCountFin k l J H).indicator
    (twoBlockReductionDomain_measurable k l L D)).comp (measurable_rect_mul measurable_const hu)

theorem lowOrderCountFin_qr (k l : ℕ) (J L D H : ℝ) :
    (∫⁻ A in qrUpper ⁻¹' twoBlockReductionDomain k l L D,
      lowOrderCountFin k l J H A ∂matrixVolume (Fin (k+l)) (Fin (k+l))) =
    qrSphereMass (k+l) * ∫⁻ t, twoBlockDensity (k := k) (l := l) t *
      ∫⁻ u, lowOrderSlice k l J L D H t u := by
  let S := twoBlockReductionDomain k l L D
  have hs : MeasurableSet S := twoBlockReductionDomain_measurable k l L D
  rw [← lintegral_indicator (hs.preimage measurable_qrUpper)]
  rw [matrix_qr_integral ((measurable_lowOrderCountFin k l J H).indicator (hs.preimage measurable_qrUpper))]
  · congr 1
    apply lintegral_congr
    intro t
    congr 1
    apply lintegral_congr
    intro u
    unfold lowOrderSlice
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
        lowOrderCountFin_left_orthogonal J H hu]
    · rw [Set.indicator_of_notMem (mt h.mp ha), Set.indicator_of_notMem ha]

theorem lowOrder_shear_subset (t : Fin (k+l) → ℝ)
    (u : UpperPair k → ℝ) (v : UpperPair l → ℝ) (J L D H : ℝ) :
    let R := diagonal (exp ∘ (fun i : Fin k => t (i.castAdd l))) * unitUpper u
    let S := diagonal (exp ∘ (fun i : Fin l => t (i.natAdd k))) * unitUpper v
    (∫⁻ X, lowOrderSlice k l J L D H t (joinUpper (u,v,unitUpper u * X))
      ∂matrixVolume (Fin k) (Fin l)) ≤
    ∫⁻ X in matrixCube (Fin k) (Fin l), lowOrderCount J H (fromBlocks R (R * X) 0 S)
      ∂matrixVolume (Fin k) (Fin l) := by
  dsimp only
  rw [← lintegral_indicator (matrixCube_measurable _ _)]
  apply lintegral_mono
  intro X
  dsimp only [lowOrderSlice]
  by_cases hm : diagonal (exp ∘ t) * unitUpper (joinUpper (u,v,unitUpper u * X)) ∈
      twoBlockReductionDomain k l L D
  · have hx := ((twoBlockReductionDomain_pullback t u v X L D).mp hm).2.2.1
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hx, twoBlockReductionDomain_reconstruct hm,
      twoBlockR_join, twoBlockS_join, twoBlockX_join, lowOrderCountFin_block]
  · rw [Set.indicator_of_notMem hm]
    exact zero_le

end
end Matrices
