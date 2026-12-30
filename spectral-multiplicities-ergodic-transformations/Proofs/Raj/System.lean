module
public import Proofs.Raj.Mix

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

def StrongMix (μ : Measure Shift) (mp : ∀ i, MeasurePreserving (rotate i) μ μ) :=
  ∀ f g : Lp ℂ 2 μ,
  Tendsto (fun n => inner ℂ f (Lp.compMeasurePreserving _ (mp n) g))
    cofinite (𝓝 ((∫ x, g x ∂μ) * conj (∫ x, f x ∂μ)))

lemma mixing [NullSingletonClass ρ] (hK : ∀ᵐ x ∂ρ, x ∈ K) (hc : IsClosed K)
    (hi : IndependentMod L (fun x : K => x.val)) (hd : Fades ρ) (h : Law ρ μ) :
    StrongMix μ (invariant h) := by
  obtain ⟨u,hu⟩ := series hK hc hi one_pos
  obtain ⟨U,hU,H⟩ := conjugacy hu h
  have hc' : U (ContinuousMap.toLp 2 μ ℂ 1) =ᵐ[chaos ρ 1] atom := by
    have eq : wave ρ μ one = ContinuousMap.toLp 2 μ ℂ 1 := by simp [wave,vec,poly,value]
    rw [← eq,hU]
    exact constant_image hu hK hi one_pos
  have he := expectation hK hi one_pos U hc'
  intro f g
  rw [← he f,← he g]
  apply (mixing_limit hK hi one_pos hd (U f) (U g)).congr
  intro n
  rw [← H,U.inner_map_map]
  simp

lemma letter_norm (ρ : Measure Torus) [IsProbabilityMeasure ρ] (i : ℤ) :
    ‖vec ρ (letter i)‖ = 1 := by
  have H := pair_integral (ρ:=ρ) (letter i) (letter i)
  simp [poly,Complex.mul_conj,Complex.normSq_eq_norm_sq] at H
  norm_cast at H
  nlinarith [norm_nonneg (vec ρ (letter i))]

lemma law_diffuse (h : Law ρ μ) (hm : StrongMix μ (invariant h)) : NullSingletonClass μ := by
  constructor
  intro x
  let s := measurableSet_singleton x
  let a := (letter 0).value
  let f := indicatorConstLp 2 s (measure_ne_top μ _) (1:ℂ)
  let g := ContinuousMap.toLp 2 μ ℂ a
  have eq (n : ℤ) : ‖inner ℂ f (Lp.compMeasurePreserving _ (invariant h n) g)‖ = μ.real {x} := by
    unfold f
    rw [L2.inner_indicatorConstLp_one]
    have he : Lp.compMeasurePreserving _ (invariant h n) g =ᵐ[μ] fun y => a (rotate n y) := by
      exact (Lp.coeFn_compMeasurePreserving g (invariant h n)).trans
        ((invariant h n).quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ a))
    rw [integral_congr_ae (ae_restrict_of_ae he),integral_singleton,norm_smul,
      Real.norm_of_nonneg measureReal_nonneg,show ‖a _‖ = 1 from Word.unit _ _,mul_one]
  have hi : (∫ y, g y ∂μ) = Complex.exp (-(1:ℂ)/2) := by
    rw [integral_congr_ae (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ a)]
    unfold a
    rw [h,letter_norm]
    norm_num
  have hh := (hm f g).norm
  simp_rw [eq,hi] at hh
  have hlim := tendsto_nhds_unique hh tendsto_const_nhds
  unfold f at hlim
  rw [norm_mul,integral_indicatorConstLp,RCLike.norm_conj,norm_smul,norm_one,
    Real.norm_of_nonneg measureReal_nonneg,mul_one,Complex.norm_exp] at hlim
  have hlt : Real.exp ((-(1:ℂ)/2).re) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  by_contra hn
  exact (mul_lt_of_lt_one_left (ENNReal.toReal_pos hn (measure_ne_top μ _)) hlt).ne hlim

end SpectralMultiplicity.Raj
