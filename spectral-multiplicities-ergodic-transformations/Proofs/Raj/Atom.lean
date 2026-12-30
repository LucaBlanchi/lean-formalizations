module
public import Proofs.Raj.Arc
public import Proofs.Raj.Fading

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
variable {K : Set Torus} {L : AddSubgroup Torus} {q r n : ℕ}
    {u : Word → Lp ℂ 2 (chaos ρ q)}

def atom : Torus → ℂ := ({0} : Set Torus).indicator (fun _ => 1)
lemma atom_meas : Measurable atom := measurable_const.indicator (measurableSet_singleton _)

lemma atom_factors [NullSingletonClass ρ] (hK : ∀ᵐ x ∂ρ, x ∈ K)
    (hi : IndependentMod L (fun x : K => x.val)) (hq : 0 < q) :
    Factors ρ q atom (fun _ => 0) := by
  intro k
  filter_upwards [typical hK k] with z hz
  cases k with
  | zero => simp [atom,freq]
  | succ k => simp [atom,nz hi hq hz]

lemma mass_zero [NullSingletonClass ρ] (hK : ∀ᵐ x ∂ρ, x ∈ K)
    (hi : IndependentMod L (fun x : K => x.val)) (hq : 0 < q) :
    chaos ρ q {0} = 1 := by
  have H := poisson atom_meas continuous_const (atom_factors hK hi hq)
  rw [atom,integral_indicator (measurableSet_singleton _),integral_singleton,
    integral_zero,← Complex.exp_eq_exp_ℂ,Complex.exp_zero,Complex.real_smul,mul_one] at H
  have h : (chaos ρ q).real {0} = 1 := by exact_mod_cast H
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp (by simpa [Measure.real] using h)

lemma constant_image [NullSingletonClass ρ] (hu : Realizes ρ q u) (hK : ∀ᵐ x ∂ρ, x ∈ K)
    (hi : IndependentMod L (fun x : K => x.val)) (hq : 0 < q) :
    u one =ᵐ[chaos ρ q] atom := by
  apply lift_ae (P:=fun t => u one t = atom t) (measurableSet_eq_fun (by fun_prop) atom_meas)
  intro k
  filter_upwards [hu one k,atom_factors hK hi hq k] with z hz ht
  simp only [hz,ht,poly,ContinuousMap.zero_apply]

def residual (ρ : Measure Torus) (q : ℕ) := (chaos ρ q).restrict ({0} : Set Torus)ᶜ
instance : IsFiniteMeasure (residual ρ q) := by unfold residual; infer_instance

lemma concentrated [NullSingletonClass ρ] (hK : ∀ᵐ x ∂ρ, x ∈ K)
    (hc : IsClosed K) (q : ℕ) : ∀ᵐ t ∂residual ρ q, t ∈ off K q := by
  have e : ∀ᵐ t ∂chaos ρ q, t ∈ arc K q := by
    apply lift_ae (arc_mble hc q)
    intro k
    filter_upwards [typical hK k] with z hz using Set.mem_iUnion.mpr ⟨k,z,hz,rfl⟩
  filter_upwards [ae_restrict_of_ae e,ae_restrict_mem (measurableSet_singleton (0:Torus)).compl]
    with t ht ht' using ⟨ht,ht'⟩

end SpectralMultiplicity.Raj
