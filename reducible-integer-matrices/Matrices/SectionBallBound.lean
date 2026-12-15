module

public import Matrices.CellHeight
public import Matrices.HeightMinima

@[expose] public section


namespace Matrices
open Submodule Module MeasureTheory Metric
noncomputable section

/-- The uniform lattice-ball bound when height is at most its radius. -/
theorem section_ball_bound {n : ℕ} (P : Submodule ℚ (Fin n → ℚ)) {d : ℕ}
    (hd : finrank ℚ P = d) {R : ℝ} (hR : 0 ≤ R) (hH : rationalHeight P ≤ R) :
    let S := {x : euclideanSpan P | x ∈ euclideanSection P ∧ ‖x‖ ≤ R}
    (S.ncard : ℝ) ≤ ((1+cellHeightCost d)*R)^d *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / rationalHeight P := by
  intro S
  let L := euclideanSection P
  have hr := latticeCellRadius_le_covolume L (fun x hx h0 => section_minimum P hx h0)
  change latticeCellRadius L ≤ cellHeightCost (finrank ℝ (euclideanSpan P)) * rationalHeight P at hr
  rw [euclideanSpan_finrank,hd] at hr
  have hb := (cosetRegion_ball L 0 volume (q := 1) (by norm_num) R).2
  have he : cosetRegion L 0 1 (closedBall 0 R) = S := by
    ext x
    simp only [cosetRegion,Set.mem_ofPred_eq,mem_closedBall,dist_zero_right,one_smul,zero_add]
    change (‖x‖ ≤ R ∧ ∃ z ∈ L,z=x) ↔ x ∈ L ∧ ‖x‖ ≤ R
    constructor
    · rintro ⟨hb,z,hz,rfl⟩
      exact ⟨hz,hb⟩
    · rintro ⟨hx,hb⟩
      exact ⟨hb,x,hx,rfl⟩
  rw [he,one_pow,one_mul] at hb
  have ht : R+1*latticeCellRadius L ≤ (1+cellHeightCost d)*R := by
    have hh := hr.trans (mul_le_mul_of_nonneg_left hH (cellHeightCost_nonneg d))
    linarith
  have hvol := measureReal_mono (μ := (volume : Measure (euclideanSpan P))) (closedBall_subset_closedBall ht)
    (isBounded_closedBall (x := (0:euclideanSpan P)) (r := (1+cellHeightCost d)*R)).measure_lt_top.ne
  have hm := hb.trans hvol
  have hradius : 0 ≤ (1+cellHeightCost d)*R := mul_nonneg (by linarith [cellHeightCost_nonneg d]) hR
  rw [measureReal_def,Measure.addHaar_closedBall volume _ hradius,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hradius _),
    volume_unit_ball_of_finrank ((euclideanSpan_finrank P).trans hd)] at hm
  rw [euclideanSpan_finrank,hd] at hm
  exact (le_div_iff₀ (rationalHeight_pos P)).mpr hm

end
end Matrices
