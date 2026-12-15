module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Matrices.BinaryPolarIntegral
public import Matrices.QRSphereMass

@[expose] public section


namespace Matrices
open Real MeasureTheory Set Submodule Module Metric Filter
open scoped ENNReal Topology
noncomputable section

variable {n : ℕ}

def planeBall (n : ℕ) := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)

theorem planeBall_pos (n : ℕ) : 0 < planeBall n :=
  ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_ne_top

def planeAverage (w : PlaneWeight n) : ℝ :=
  (angleIntegral w).toReal / ((n:ℝ) * planeBall n * ((n:ℝ)-1) * planeBall (n-1))

def planeConstant (n : ℕ) : ℝ :=
  ((n:ℝ)-1) * π * planeBall n * planeBall (n-1) /
    (24 * realZetaNat (n-1) * realZetaNat n)

theorem planeAverage_const (hn : 2 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    planeAverage (n := n) (fun _ => c) = c := by
  let E := EuclideanSpace ℝ (Fin n)
  have he (u : sphere (0:E) 1) : finrank ℝ (ℝ ∙ u.val)ᗮ = n-1 := by
    have hh := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere u)] at hh
    rw [show finrank ℝ E = n by simp [E]] at hh
    omega
  have hh (u : sphere (0:E) 1) : (volume : Measure (ℝ ∙ u.val)ᗮ).toSphere univ =
      ((n-1 : ℕ) : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin (n-1))) 1) := by
    rw [Measure.toSphere_apply_univ,he u,volume_unit_ball_of_finrank (he u)]
  have hp : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have h₁ := planeBall_pos n
  have h₂ := planeBall_pos (n-1)
  have ht : 0 < (n:ℝ) * planeBall n * ((n:ℝ)-1) * planeBall (n-1) :=
    mul_pos (mul_pos (mul_pos (by linarith) h₁) (by linarith)) h₂
  rw [planeAverage,div_eq_iff ht.ne',angleIntegral]
  simp only [lintegral_const,hh,Measure.toSphere_apply_univ,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,ENNReal.toReal_natCast,Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one,planeBall,measureReal_def]
  ring

theorem pairIntegral_limit (hn : 2 ≤ n) (w : PlaneWeight n) (hw : ∀ W, 0 ≤ w W)
    (hc : ∀ p : PlanePair n, 0 < binaryArea p.1 p.2 → ContinuousAt (pairWeight w) p) :
    Tendsto (fun Y => pairIntegral Y w) atTop
      (𝓝 (1 / (2*(n:ℝ)) * (π/3) * (angleIntegral w).toReal)) := by
  have he : Tendsto (fun Y : ℝ => 1/Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht := ((he.const_sub (π/3)).const_mul (1/(2*(n:ℝ)))).mul_const (angleIntegral w).toReal
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with Y hY
  have hp : 0 ≤ π/3 - 1/Y := by linarith [pi_gt_three,one_div_le_one_div_of_le zero_lt_one hY]
  have hh : 0 ≤ᵐ[volume] binaryCut Y false (pairWeight w) := by
    apply Eventually.of_forall
    intro p
    unfold binaryCut
    split
    · exact hw _
    · exact le_rfl
  rw [pairIntegral,integral_eq_lintegral_of_nonneg_ae hh (measurable_binaryCut w Y hc).aestronglyMeasurable,
    binary_angular_factor hn w hY hc,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal (by positivity)]

theorem primitive_plane_asymptotic (hn : 2 < n) {M : ℝ} (hm : 0 ≤ M)
    (w : PlaneWeight n) (hw : ∀ W, 0 ≤ w W) (hb : ∀ W, |w W| ≤ M)
    (hc : ∀ p : PlanePair n, 0 < binaryArea p.1 p.2 → ContinuousAt (pairWeight w) p) :
    Tendsto (normalizedSum n (primitiveWeight (ratWeight w))) atTop
      (𝓝 (planeConstant n * planeAverage w)) := by
  have hh := planes_of_cut_integral hn hm w hw hb hc (pairIntegral_limit hn.le w hw hc)
  have hp : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h₁ := planeBall_pos n
  have h₂ := planeBall_pos (n-1)
  have h₃ : 0 < (n:ℝ)-1 := by linarith
  have h₄ := realZetaNat_pos (n := n-1) (by omega)
  have h₅ := realZetaNat_pos (n := n) (by omega)
  convert hh using 2
  rw [planeConstant,planeAverage]
  field_simp
  ring

end
end Matrices
