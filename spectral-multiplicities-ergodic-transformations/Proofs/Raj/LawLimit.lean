module
public import Proofs.Raj.Mixture

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {p : ℕ → ℕ} {i j : ℤ} {k : ℕ} {a : Shift → Fin k}

def pairLaw (μ : Measure Shift) [IsProbabilityMeasure μ]
    (ha : ∀ i, MeasurableSet {x | a x = i}) (d : ℕ) (n : ℤ) : ProbabilityMeasure PairSpace :=
  ⟨μ.map (values a d n), (Measure.isProbabilityMeasure_map_iff
    (values_meas ha d n).aemeasurable).mpr inferInstance⟩

lemma identify (h : Law ρ μ) (hd : Fades ρ)
    (hp : Tendsto p atTop atTop) (n : ℕ → ℤ)
    (ha : ∀ i, MeasurableSet {x | a x = i}) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hl : Tendsto (fun m => μ.real (hit a (n m))) atTop (𝓝 b))
    {ν : ProbabilityMeasure PairSpace}
    (ht : Tendsto (fun m => pairLaw μ ha (p m) (n m)) atTop (𝓝 ν)) :
    (ν : Measure PairSpace) = law2 b := by
  have := prob_law hb
  apply pair_unique
  rintro ⟨i,j⟩
  change (∫ x, char i j x ∂(ν : Measure PairSpace)) = ∫ x, char i j x ∂law2 b
  rw [int_law hb]
  by_cases hij : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hij;simp [char]
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht
    (BoundedContinuousFunction.mkOfCompact (ch (i,j)))
  apply tendsto_nhds_unique hlim
  have H := moments h hd (not_and_or.mp hij) hp n ha
  have e : Tendsto (fun m => if i+j = 0 then (μ.real (hit a (n m)):ℂ) else 0)
      atTop (𝓝 ((b:ℂ)*(if i+j = 0 then 1 else 0))) := by
    by_cases h0 : i+j = 0
    · simpa [h0] using hl.ofReal
    simp [h0]
  have E : (if i = 0 then (1:ℂ) else 0)*(if j = 0 then 1 else 0) = 0 := by
    rcases not_and_or.mp hij with h1|h1 <;> simp [h1]
  rw [E,mul_zero,add_zero,← zero_add ((b:ℂ)*_)]
  apply (H.add e).congr
  intro m
  change (_ - _ + _) = ∫ x, char i j x ∂(μ.map (values a (p m) (n m)))
  rw [sub_add_cancel,integral_map (values_meas ha _ _).aemeasurable
    (char_cont i j).aestronglyMeasurable]

end SpectralMultiplicity.Raj
