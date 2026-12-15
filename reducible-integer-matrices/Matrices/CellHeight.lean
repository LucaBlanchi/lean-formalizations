module

public import Matrices.CellBall
public import Matrices.MinimaProduct
public import Matrices.QRSphereMass

@[expose] public section


namespace Matrices
open Module Submodule MeasureTheory Metric
noncomputable section

def cellHeightCost (d : ℕ) :=
  (d:ℝ) * ((d:ℝ) * 2^d * (2^d * ((d:ℝ)*2^d*2^d)^d))

theorem cellHeightCost_nonneg (d : ℕ) : 0 ≤ cellHeightCost d := by
  unfold cellHeightCost
  positivity

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hmin : ∀ x ∈ L, x ≠ 0 → 1 ≤ ‖x‖)

include hmin

omit [MeasurableSpace E] [BorelSpace E] in
theorem lattice_successive_one {i : ℕ} (hi : i < finrank ℝ E) :
    1 ≤ successive L i := by
  obtain ⟨v,w,u,h,hv,hs⟩ := exists_reduced_frame L IsZLattice.span_top rfl
  have he := h.large_span_rank hv ⟨i,hi⟩
  rw [hs] at he
  unfold successive
  refine le_csInf ⟨_, by positivity, he⟩ ?_
  intro t ht
  by_contra! hlt
  have hb : span ℝ {x : E | x ∈ L ∧ ‖x‖ ≤ t} = ⊥ := by
    apply eq_bot_iff.mpr
    apply span_le.mpr
    intro x hx
    apply (Submodule.mem_bot ℝ).mpr
    exact by_contra fun hn => hlt.not_ge ((hmin x hx.1 hn).trans hx.2)
  have he' := ht.2
  rw [hb, finrank_bot] at he'
  omega

theorem latticeCellRadius_le_covolume :
    latticeCellRadius L ≤ cellHeightCost (finrank ℝ E) * ZLattice.covolume L := by
  let d := finrank ℝ E
  by_cases hd : d = 0
  · simp [latticeCellRadius, cellHeightCost, show finrank ℝ E = 0 from hd]
  have hl : successive L (d-1) ≤ ((d:ℝ)*2^d*2^d)^d * ZLattice.covolume L := by
    refine le_trans ?_ (minima_product L IsZLattice.span_top (rfl : finrank ℝ E = d)).2
    let j : Fin d := ⟨d-1, by omega⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact le_mul_of_one_le_right (zero_le_one.trans (lattice_successive_one L hmin j.isLt))
      (Finset.one_le_prod₀ fun k _ => lattice_successive_one L hmin k.isLt)
  unfold latticeCellRadius cellHeightCost
  dsimp only
  simp only [mul_assoc]
  simp only [mul_assoc] at hl
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity))
      (by positivity)) (by positivity)) (by positivity)

theorem lattice_coset_ball_lower (x : E) {q T : ℝ} (hq : 0 < q)
    (ht : (2 * q * cellHeightCost (finrank ℝ E))^2 ≤ T)
    (hd : ZLattice.covolume L ≤ Real.sqrt T) :
    let d := finrank ℝ E
    (T/2)^d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      (cosetRegion L x q (closedBall 0 T)).ncard * (q ^ d * ZLattice.covolume L) := by
  have := FiniteDimensional.proper ℝ E
  have ht' := (sq_nonneg _).trans ht
  have hc := latticeCellRadius_le_covolume L hmin
  have he := (Real.le_sqrt_of_sq_le ht)
  have hb := mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hd
    (cellHeightCost_nonneg _))) hq.le
  have hr : T/2 ≤ T - q * latticeCellRadius L := by
    linarith only [hb, mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg T), Real.sq_sqrt ht']
  refine le_trans ?_ (cosetRegion_ball L x volume hq T).1
  rw [measureReal_def, ← volume_unit_ball_of_finrank (rfl : finrank ℝ E = _)]
  refine le_trans (b := volume.real (closedBall (0:E) (T/2))) ?_
    (measureReal_mono (closedBall_subset_closedBall hr) isBounded_closedBall.measure_lt_top.ne)
  rw [measureReal_def, Measure.addHaar_closedBall' volume _ (by positivity : 0 ≤ T/2),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  exact mul_le_mul_of_nonneg_left (measureReal_mono ball_subset_closedBall isBounded_closedBall.measure_lt_top.ne) (by positivity)

end
end Matrices
