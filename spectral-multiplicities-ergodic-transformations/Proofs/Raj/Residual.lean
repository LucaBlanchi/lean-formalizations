module
public import Proofs.Raj.Atom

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

omit [IsProbabilityMeasure ρ] in
lemma factors_fourier (q : ℕ) (n : ℤ) :
    Factors ρ q (fourier n) (fun z => fourier (n*q) (angle z)) := by
  intro k
  apply ae_of_all
  intro z
  have add (s : Finset (Fin k)) :
      (∏ i ∈ s, fourier (n*q) (angle (z i))) = fourier (n*q) (∑ i ∈ s, angle (z i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih]; simp [smul_add,toCircle_add]
  rw [add,freq]
  simp only [fourier_apply,mul_smul,natCast_zsmul]

lemma chaos_coeff (q : ℕ) (n : ℤ) :
    coeff (chaos ρ q) n = Complex.exp
      ((1/2:ℂ) * (coeff ρ (n*q) + conj (coeff ρ (n*q)))) := by
  rw [coeff,poisson (fourier n).continuous.measurable (by fun_prop) (factors_fourier q n),
    sym_int,← Complex.exp_eq_exp_ℂ,coeff,← integral_conj]
  simp only [fourier_apply,zsmul_neg,toCircle_neg,Circle.coe_inv_eq_conj]

lemma fades_residual [NullSingletonClass ρ] (hK : ∀ᵐ x ∂ρ, x ∈ K)
    (hi : IndependentMod L (fun x : K => x.val)) (hq : 0 < q) (hd : Fades ρ) :
    Fades (residual ρ q) := by
  have h : Tendsto (fun n : ℤ => coeff ρ (n*q)) cofinite (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mpr hd).comp
      (show Injective (fun n : ℤ => n*q) from
        fun _ _ he => mul_right_cancel₀ (by positivity : (q:ℤ) ≠ 0) he).tendsto_cofinite
  have H := (((h.add (continuous_star.continuousAt.tendsto.comp h)).const_mul
    (1/2:ℂ)).cexp).sub_const 1
  simp only [star_zero,add_zero,mul_zero,Complex.exp_zero,sub_self] at H
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply H.congr
  intro n
  change Complex.exp ((1/2:ℂ) * (coeff ρ (n*q) + conj (coeff ρ (n*q)))) - 1 = _
  rw [← chaos_coeff,coeff,← integral_add_compl (measurableSet_singleton 0)
    (intF (chaos ρ q) n),integral_singleton]
  simp [Measure.real,mass_zero hK hi hq,coeff,residual]

end SpectralMultiplicity.Raj
