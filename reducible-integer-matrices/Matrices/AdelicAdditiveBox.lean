module

public import Matrices.AdelicAdditiveVolume
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Classical ENNReal NNReal
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def additiveBox (Y : ℝ≥0) : Set (AdeleRing (𝓞 K) K) :=
  {x | additiveInfinityHomeomorph K x.1 ∈ convexBodyLT K (fun _ => Y) ∧
    x.2 ∈ Set.range (additiveIntegralMap (𝓞 K) K)}

theorem additiveBox_arch_open (Y : ℝ≥0) : IsOpen (convexBodyLT K (fun _ => Y)) := by
  exact (isOpen_set_pi Set.finite_univ (fun _ _ => Metric.isOpen_ball)).prod
    (isOpen_set_pi Set.finite_univ (fun _ _ => Metric.isOpen_ball))

theorem additiveBox_measurable (Y : ℝ≥0) : MeasurableSet (additiveBox K Y) := by
  have hf : Continuous (fun x : AdeleRing (𝓞 K) K => x.1) := continuous_fst
  have hg : Continuous (fun x : AdeleRing (𝓞 K) K => x.2) := continuous_snd
  exact (((additiveBox_arch_open K Y).preimage
    ((additiveInfinityHomeomorph K).continuous.comp hf)).inter
    ((additiveIntegralMap_embedding (𝓞 K) K).isOpen_range.preimage hg)).measurableSet

theorem additiveBox_volume (Y : ℝ≥0) :
    additiveAdeleHaar (𝓞 K) K (additiveBox K Y) =
      (adelicSqrtDiscr K)⁻¹ * (2 ^ nrComplexPlaces K *
        ((convexBodyLTFactor K : ℝ≥0∞) * Y ^ Module.finrank ℚ K)) := by
  rw [additiveBox,additiveAdeleHaar_mixed (𝓞 K) K _ (additiveBox_arch_open K Y).measurableSet,
    convexBodyLT_volume,Finset.prod_pow_eq_pow_sum,sum_mult_eq,ENNReal.coe_pow]

theorem additiveBox_bound (Y : ℝ≥0) :
    (adelicSqrtDiscr K)⁻¹ * (Y:ℝ≥0∞)^Module.finrank ℚ K ≤
      additiveAdeleHaar (𝓞 K) K (additiveBox K Y) := by
  rw [additiveBox_volume]
  apply mul_le_mul_right
  exact (le_mul_of_one_le_left' (show (1:ℝ≥0∞) ≤ convexBodyLTFactor K from
    by exact_mod_cast one_le_convexBodyLTFactor K)).trans
      (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num)))

theorem additiveBox_sub {Y : ℝ≥0} {x y : AdeleRing (𝓞 K) K}
    (hx : x ∈ additiveBox K Y) (hy : y ∈ additiveBox K Y) :
    x-y ∈ additiveBox K (2*Y) := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  refine ⟨?_,(additiveIntegralMap (𝓞 K) K).range.sub_mem hx.2 hy.2⟩
  change e (x.1-y.1) ∈ convexBodyLT K (fun _ => 2*Y)
  rw [map_sub]
  constructor
  · intro i _
    have h₁ := mem_ball_zero_iff.mp (hx.1.1 i (Set.mem_univ _))
    have h₂ := mem_ball_zero_iff.mp (hy.1.1 i (Set.mem_univ _))
    apply mem_ball_zero_iff.mpr
    change ‖(e x.1).1 i-(e y.1).1 i‖ < _
    exact (norm_sub_le _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (by simp [two_mul]))
  · intro i _
    have h₁ := mem_ball_zero_iff.mp (hx.1.2 i (Set.mem_univ _))
    have h₂ := mem_ball_zero_iff.mp (hy.1.2 i (Set.mem_univ _))
    apply mem_ball_zero_iff.mpr
    change ‖(e x.1).2 i-(e y.1).2 i‖ < _
    exact (norm_sub_le _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (by simp [two_mul]))

end
end Matrices
