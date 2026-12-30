module
public import Proofs.Raj.CharAlg
public import Proofs.Raj.UniformCircle

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate

def diag (z : Circle) : PairSpace := (z,z)
def law2 (b : ℝ) : Measure PairSpace :=
  (ENNReal.ofReal b) • (uniform.map diag) + (ENNReal.ofReal (1-b)) • (uniform.prod uniform)

lemma mdi : Measurable diag := measurable_id.prodMk measurable_id
instance pd : IsProbabilityMeasure (uniform.map diag) :=
  (Measure.isProbabilityMeasure_map_iff mdi.aemeasurable).mpr uprob

variable {b : ℝ}

lemma prob_law (hb : b ∈ Set.Icc (0:ℝ) 1) : IsProbabilityMeasure (law2 b) := by
  constructor
  simp [law2, ← ENNReal.ofReal_add hb.1 (sub_nonneg.mpr hb.2)]

lemma finite_part (d : ℝ) (σ : Measure PairSpace) [IsProbabilityMeasure σ] :
    IsFiniteMeasure (ENNReal.ofReal d • σ) :=
  ⟨by simp [ENNReal.ofReal_lt_top]⟩

lemma int_law (hb : b ∈ Set.Icc (0:ℝ) 1) (i j : ℤ) :
    (∫ x, char i j x ∂law2 b) = (b:ℂ)*(if i+j = 0 then 1 else 0) +
      (1-(b:ℂ))*((if i = 0 then 1 else 0)*(if j = 0 then 1 else 0)) := by
  have H (σ : Measure PairSpace) [IsFiniteMeasure σ] :
      Integrable (char i j) σ := ci σ (ch (i,j))
  have := finite_part b (uniform.map diag)
  have := finite_part (1-b) (uniform.prod uniform)
  rw [law2,integral_add_measure (H _) (H _),integral_smul_measure,integral_smul_measure,
    integral_map mdi.aemeasurable (char_cont i j).aestronglyMeasurable]
  have e : (fun x => char i j (diag x)) = (fun x : Circle => (x:ℂ)^(i+j)) := by
    funext x; rw [zpow_add₀ (Circle.coe_ne_zero _)]; rfl
  rw [e,upow,ENNReal.toReal_ofReal hb.1,ENNReal.toReal_ofReal (sub_nonneg.mpr hb.2)]
  have he : (∫ x, char i j x ∂uniform.prod uniform) =
      (∫ x, (x:ℂ)^i ∂uniform) * ∫ x, (x:ℂ)^j ∂uniform := by
    exact integral_prod_mul (μ:=uniform) (ν:=uniform) (fun x : Circle => (x:ℂ)^i) (fun x : Circle => (x:ℂ)^j)
  rw [he,upow,upow];simp [Complex.real_smul]

lemma mass_law (hb : b ∈ Set.Icc (0:ℝ) 1) (A B : Set Circle) (ha : MeasurableSet A)
    (hc : MeasurableSet B) :
    (law2 b).real (A ×ˢ B) = b * uniform.real (A ∩ B) +
      (1-b)*(uniform.real A * uniform.real B) := by
  have := finite_part b (uniform.map diag)
  have := finite_part (1-b) (uniform.prod uniform)
  rw [Measure.real,law2,Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.smul_apply,Measure.smul_apply,Measure.map_apply mdi (ha.prod hc),Measure.prod_prod]
  simp only [smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hb.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hb.2)]
  rfl

end SpectralMultiplicity.Raj
