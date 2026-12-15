module

public import Matrices.BalancedChartQR
public import Matrices.BalancedGapBound
public import Matrices.RationalHeightLower

@[expose] public section


namespace Matrices
open Matrix Module Submodule Real Finset
open scoped Matrix.Norms.Elementwise
noncomputable section

def balancedSpread (n : ℕ) (a : ℝ) : ℝ := gapSpread n a + (n:ℝ)^2*2*gapSpread n a

theorem balancedSpread_pos (n : ℕ) (a : ℝ) : 0 < balancedSpread n a := by
  unfold balancedSpread gapSpread
  positivity

def balancedRadiusCost (n d : ℕ) (a : ℝ) :=
  (d:ℝ) * ((d:ℝ)*2^d * (2^d*(3*balancedCoverCost n (balancedSpread n a))))

theorem balancedRadiusCost_pos {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (a : ℝ) :
    0 < balancedRadiusCost n d a := by
  have hh := balancedCoverCost_pos hn (balancedSpread_pos n a)
  unfold balancedRadiusCost
  positivity

set_option maxHeartbeats 800000 in
theorem balanced_chart_cell_radius (d : Fin 2 → ℕ) {T B D a : ℝ} (ha : 0 ≤ a)
    (p : FlagChartParams (flagSizes d)) (ht : p.1 ∈ flagLogRegion d T B D)
    (hu : p.2.1 ∈ flagUnitCube (flagSizes d))
    (hgap : ∀ i (j : Fin (d i)), p.1 i j.succ - p.1 i j.castSucc ≤ a) :
    let m := flagSizes d
    let l := flagLevel m
    let n := ∑ i,m i
    ∀ (γ : GL (Fin n) ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
      (W : ℕ → RatSpace n), HasFlagColumns m γ W → IsUnit G → ‖G‖ < 2 → ‖G⁻¹‖ < 2 →
      qrUpper (G * (integralGLMap _ γ).val) = flagQRChart m p →
      ∀ e : EuclideanSpace ℝ (FlagEntry l) ≃L[ℝ] EuclideanSpace ℝ (FlagEntry l),
      e.toLinearMap = (flagEntryTransport l (qrUpper (integralGLMap _ γ).val)
        (qrUpper (integralGLMap _ γ).val)⁻¹).toEuclideanLin →
      latticeCellRadius (entryLattice e) ≤ balancedRadiusCost n (flagEntryDimension m) a *
        rationalHeight (W 1) ^ ((m 1 : ℝ)⁻¹) := by
  intro m l n γ G W had hg hgi hgi' hchart e he
  let R := flagQRChart m p
  let H := rationalHeight (W 1) ^ ((m 1 : ℝ)⁻¹)
  have hk : 0 < m 1 := Nat.succ_pos _
  have hn : 0 < n := hk.trans_le (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hH : 1 ≤ H := one_le_rpow (one_le_rationalHeight _) (by positivity)
  have h₀ : H^(m 1) = rationalHeight (W 1) := by
    unfold H
    rw [← rpow_mul_natCast (rationalHeight_pos _).le,inv_mul_cancel₀ (by positivity),rpow_one]
  have hc : (univ.filter (fun i => l i ≠ 0)).card = m 1 := by
    rw [← flagLevel_fiber m 1]
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and]
    change l i ≠ 0 ↔ l i = 1
    omega
  have hd : ∀ i, 0 < R i i := by
    intro i
    rw [show R = flagQRChart m p from rfl,flagQRChart,logUnitUpper_diag]
    exact exp_pos _
  have hr : R.IsUpperTriangular := logUnitUpper_upper _ _
  have hr' : IsUnit R.det := by
    rw [det_of_isUpperTriangular hr]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_pos (fun i _ => hd i)).ne'
  obtain ⟨Q,hq,h⟩ := unit_qr_decomp _ (hg.mul (integralGLMap _ γ).isUnit)
  rw [hchart] at h
  have hi (i j) : |G i j| ≤ 2 := by
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_entry_le_entrywise_sup_norm G).trans hgi.le
  have hi' (i j) : |G⁻¹ i j| ≤ 2 := by
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_entry_le_entrywise_sup_norm G⁻¹).trans hgi'.le
  have hh : (∏ i with l i = 0, |qrUpper (integralGLMap _ γ).val i i|) = H^(m 1) := by
    rw [h₀]
    refine Eq.trans ?_ (flag_prefix_det m γ W had (0 : Fin 1))
    apply Finset.prod_congr _ fun _ _ => rfl
    ext i
    simp only [mem_filter,mem_univ,true_and]
    change l i = 0 ↔ l i < 1
    omega
  have hmin := trailing_diag_lower l hc γ G Q R h hq hr' hr (G.isUnit_iff_isUnit_det.mp hg)
    hi' (zero_lt_one.trans_le hH) (show 0 < gapSpread n a from exp_pos _) hh hd
    (fun i j h₁ h₂ => chart_diag_comparison p ht ha hgap i j (by change l i = l j; omega))
  let i₀ : Fin n := orderedBlockIndex m ⟨0,⟨0,Nat.succ_pos _⟩⟩
  have hi₀ : l i₀ = 0 := by simp [l,i₀,flagLevel]
  have hu' := balancedSpread_pos n a
  have hpos : 0 < gapSpread n a := exp_pos _
  have hcover := balanced_entry_radius l (flagLevel_mono m) i₀ hi₀ γ G Q R h hq hr' hr hi
    (G.isUnit_iff_isUnit_det.mp hg) hi' hu' hH hd (chart_diagonal_block p hu)
    (fun i j h₁ h₂ => (chart_diag_comparison p ht ha hgap i j (h₁.trans h₂.symm)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hd j).le))
    (fun j hj => (hmin j hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hpos.le) (zero_le_one.trans hH)) (hd j).le)) e he
  let E := EuclideanSpace ℝ (FlagEntry l)
  have : Nonempty (FlagEntry l) := ⟨⟨(i₀,i₀),le_rfl⟩⟩
  have hd' : finrank ℝ E = flagEntryDimension m := by
    rw [finrank_euclideanSpace]
    exact flagEntry_card (flagLevel_fiber m)
  have hm := successive_of_cover _ (mul_pos (balancedCoverCost_pos hn hu') (zero_lt_one.trans_le hH)) hcover
    (show 0 < finrank ℝ E by rw [finrank_euclideanSpace]; exact Fintype.card_pos)
  unfold latticeCellRadius balancedRadiusCost
  rw [← hd']
  dsimp only
  simp only [mul_assoc]
  try simp only [mul_assoc] at hm
  gcongr

end
end Matrices
