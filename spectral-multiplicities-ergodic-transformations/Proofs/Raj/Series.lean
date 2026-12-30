module
public import Proofs.Raj.Poisson
public import Proofs.Raj.Descend
public import Proofs.Raj.Gram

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
variable {K : Set Torus} {L : AddSubgroup Torus} {q : ℕ}

def Realizes (ρ : Measure Torus) (q : ℕ) (u : Word → Lp ℂ 2 (chaos ρ q)) :=
  ∀ a : Word, Factors ρ q (u a) (fun z => a.poly (angle z))

omit [IsProbabilityMeasure ρ] in
lemma pull {P : Torus → Prop} (hp : ∀ᵐ t ∂chaos ρ q, P t) (n : ℕ) :
    ∀ᵐ z ∂base ρ n, P (freq q z) := by
  have h := ae_sum_iff.mp hp n
  unfold layer at h
  have hh : ENNReal.ofReal ((n.factorial:ℝ)⁻¹) ≠ 0 := by positivity
  rw [ae_iff,Measure.smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right hh,← ae_iff] at h
  exact ae_of_ae_map (freq_cont _).measurable.aemeasurable h

omit [IsProbabilityMeasure ρ] in
lemma lift_ae {P : Torus → Prop} (h : MeasurableSet {t | P t})
    (hp : ∀ n : ℕ, ∀ᵐ z ∂base ρ n, P (freq q z)) : ∀ᵐ t ∂chaos ρ q, P t := by
  apply ae_sum_iff.mpr
  intro n
  apply ae_smul_measure
  exact (ae_map_iff (freq_cont _).measurable.aemeasurable h).mpr (hp n)

lemma series [NullSingletonClass ρ] (hK : ∀ᵐ x ∂ρ, x ∈ K) (hc : IsClosed K)
    (hi : IndependentMod L (fun x : K => x.val)) (hq : 0 < q) :
    ∃ u : Word → Lp ℂ 2 (chaos ρ q), Realizes ρ q u := by
  suffices ∀ a : Word, ∃ f : Lp ℂ 2 (chaos ρ q),
      Factors ρ q f (fun z => a.poly (angle z)) by
    choose u hu using this
    exact ⟨u,hu⟩
  intro a
  obtain ⟨g,hg,h⟩ := descend hc hi hq a
  have H (n : ℕ) : ∀ᵐ z ∂base ρ n, g (freq q z) = amplify a z := by
    filter_upwards [typical hK n] with z hz using h n z hz
  have hu : MemLp g 2 (chaos ρ q) := by
    rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
    apply factors_integrable (h:=fun z => ‖a.poly (angle z)‖^2) (by fun_prop) (by fun_prop)
    intro n
    filter_upwards [H n] with z hz
    rw [hz,amplify,norm_prod,prod_pow]
  refine ⟨hu.toLp g,fun n => ?_⟩
  filter_upwards [pull (P:=fun t => hu.toLp g t = g t) hu.coeFn_toLp n,H n] with z hz hz'
  exact hz.trans hz'

variable {u : Word → Lp ℂ 2 (chaos ρ q)}

lemma series_inner (hu : Realizes ρ q u) (a b : Word) :
    inner ℂ (u a) (u b) = Complex.exp (⟪vec ρ a,vec ρ b⟫ : ℂ) := by
  rw [L2.inner_def,← pair_integral, Complex.exp_eq_exp_ℂ]
  apply poisson (by fun_prop) (by fun_prop)
  intro n
  filter_upwards [hu a n,hu b n] with z hz hz'
  simp only [RCLike.inner_apply,hz,hz',map_prod,prod_mul_distrib]

lemma series_letters (hu : Realizes ρ q u) (k : ℤ) :
    u (letter (k*q)) = ContinuousMap.toLp 2 (chaos ρ q) ℂ (fourier k) := by
  apply Lp.ext
  apply lift_ae (P:=fun t => u (letter (k*q)) t =
    ContinuousMap.toLp 2 (chaos ρ q) ℂ (fourier k) t) (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  intro n
  filter_upwards [hu (letter (k*q)) n,pull
    (P:=fun t => ContinuousMap.toLp 2 (chaos ρ q) ℂ (fourier k) t = fourier k t)
    (ContinuousMap.coeFn_toLp _ _) n] with z hz hz'
  rw [hz,hz',freq]
  have add (s : Finset (Fin n)) :
      (∏ i ∈ s, fourier (k*q) (angle (z i))) = fourier (k*q) (∑ i ∈ s, angle (z i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih]; simp [smul_add,toCircle_add]
  rw [poly,add]
  simp only [fourier_apply,mul_smul,natCast_zsmul]

end SpectralMultiplicity.Raj
