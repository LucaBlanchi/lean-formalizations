module

public import Matrices.FlagColumnSpan
public import Matrices.FlagChangedFrames
public import Matrices.FlagLiftDomain
public import Matrices.AveragingDetBound

@[expose] public section


namespace Matrices
open Matrix Module Submodule Real
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {r : ℕ}

set_option maxHeartbeats 600000 in
theorem adapted_flag_representative (d : Fin r → ℕ) {K : ℝ} (hK : 1 ≤ K) (a : ℕ) :
    let n := ∑ i, flagSizes d i
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ {T : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
      (W : ℕ → Submodule ℚ (Fin n → ℚ)), Monotone W →
      (∀ j, finrank ℚ (W j) = ∑ i with i.val < j, flagSizes d i) →
      2 ≤ T → (∀ i : Fin r, rationalHeight (W i.val) ≤ K * T^a) →
      IsUnit G → ‖G‖ < 2 → ‖G⁻¹‖ < 2 →
      ∃ γ : GL (Fin n) ℤ, qrUpper (G * (integralGLMap _ γ).val) ∈
        flagReductionDomain d T B D ∧ HasFlagColumns (flagSizes d) γ W := by
  intro n
  let C := max 1 (2 * n : ℝ)
  let D := n * log C
  have hC : 1 ≤ C := le_max_left _ _
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (log_nonneg hC)
  obtain ⟨B,hB,hbudget⟩ := flag_log_budget hK hC hD n a
  refine ⟨B,D,hB,hD,?_⟩
  intro T G W hw hd hT hh hu h hi
  let e := matrixEuclideanEquiv hu
  obtain ⟨F⟩ := changedFlag_frames e W (flagSizes d) rfl hw hd
  obtain ⟨L⟩ := flagLifts_nonempty F
  let b := (L.basis (changedLattice_full e) (by simp [n])).reindex (orderedBlockIndex (flagSizes d))
  obtain ⟨γ,hγ⟩ := matrix_euclidean_basis_gl hu b
  have hy : ∀ i j, L.y ((orderedBlockIndex (flagSizes d)).symm j) i =
      (G * (integralGLMap _ γ).val) i j := by
    intro i j
    simpa only [b,Basis.reindex_apply,FlagLifts.basis_apply] using hγ i j
  refine ⟨γ,?_,?_⟩
  · have hinv : ‖e.symm.toContinuousLinearMap‖ ≤ C :=
      (matrixEuclideanEquiv_norms hu h hi).2.trans (le_max_right _ _)
    have hc := log_nonneg hC
    have hk := log_nonneg hK
    have ht := log_nonneg (show 1 ≤ T by linarith)
    have hl := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    exact L.qr_mem _ hy (averaging_translate_log_det_bound hu h hi γ) (by positivity)
      (changedFlag_logs_lower e W F hinv hK hT hh rfl) (hbudget T hT)
  · intro j
    apply changed_columns_span hu (W j.val) (fun k => (flagLevel (flagSizes d) k).val) j.val
      ((hd j.val).trans (flagLevel_card_lt (flagSizes d) j.val).symm)
      γ (fun k => L.y ((orderedBlockIndex (flagSizes d)).symm k)) _ hy
    intro k hk
    exact F.mono (Nat.succ_le_of_lt hk) (L.level _)

end
end Matrices
