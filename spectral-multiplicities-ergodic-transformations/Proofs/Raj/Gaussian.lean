module
public import Mathlib.MeasureTheory.Group.Circle
public import Proofs.Raj.Words
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open ProbabilityTheory Word
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def eval (v : ℤ → H) : Word → H
  | one => 0
  | letter i => v i
  | prod a b => eval v a + eval v b
  | Word.star a => -eval v a

def sample (v : ℤ → H) (x : H) : Shift := fun i => Circle.exp ⟪x,v i⟫

lemma value_sample (v : ℤ → H) (a : Word) (x : H) :
    a.value (sample v x) = Complex.exp (↑⟪x, eval v a⟫ * Complex.I) := by
  induction a with
  | one => simp [eval,value]
  | letter i => rfl
  | prod a b ha hb =>
    simp [value,eval,inner_add_right,add_mul,Complex.exp_add,ha,hb]
  | star a ha =>
    simp [value,eval,ha,← Complex.exp_conj]

lemma finite_sample (v : ℤ → H) (s : Finset Word) :
    ∃ μ : ProbabilityMeasure Shift, ∀ a ∈ s,
      (∫ x, a.value x ∂(μ : Measure Shift)) = Complex.exp (- (‖eval v a‖:ℂ)^2/2) := by
  let I := s.biUnion sites
  let V := Submodule.span ℝ ((I.image v : Finset H) : Set H)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let w (i : ℤ) : V := if h : i ∈ I then ⟨v i,Submodule.subset_span (mem_image_of_mem v h)⟩ else 0
  have h (a : Word) (ha : a.sites ⊆ I) : ((eval w a : V) : H) = eval v a := by
    induction a with
    | one => rfl
    | letter i => simp [eval,w,ha (show i ∈ (letter i).sites by simp [sites])]
    | prod a b h k =>
      rw [sites,union_subset_iff] at ha
      rw [eval,Submodule.coe_add,h ha.1,k ha.2,eval]
    | star a h => rw [eval,Submodule.coe_neg,h ha,eval]
  have hs : Continuous (sample w) := by unfold sample; fun_prop
  refine ⟨⟨(stdGaussian V).map (sample w),(Measure.isProbabilityMeasure_map_iff hs.measurable.aemeasurable).mpr inferInstance⟩,?_⟩
  intro a ha
  change (∫ x, a.value x ∂(stdGaussian V).map (sample w)) = _
  rw [integral_map hs.measurable.aemeasurable a.value.continuous.aestronglyMeasurable]
  simp_rw [value_sample]
  rw [← charFun_apply,charFun_stdGaussian,← h a (subset_biUnion_of_mem sites ha)]
  rfl

lemma realization (v : ℤ → H) :
    ∃ μ : ProbabilityMeasure Shift, ∀ a : Word,
      (∫ x, a.value x ∂(μ : Measure Shift)) = Complex.exp (- (‖eval v a‖:ℂ)^2/2) := by
  let A (a : Word) := {μ : ProbabilityMeasure Shift |
    (∫ x, a.value x ∂(μ : Measure Shift)) = Complex.exp (- (‖eval v a‖:ℂ)^2/2)}
  have hc (a : Word) : IsClosed (A a) := by
    refine isClosed_eq (continuous_iff_continuousAt.mpr fun μ => ?_) continuous_const
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      (continuousAt_id (x:=μ)) (BoundedContinuousFunction.mkOfCompact a.value)
  obtain ⟨μ,hμ⟩ := CompactSpace.iInter_nonempty hc (fun s => by
    obtain ⟨μ,hμ⟩ := finite_sample v s
    exact ⟨μ,Set.mem_iInter₂.mpr hμ⟩)
  exact ⟨μ,Set.mem_iInter.mp hμ⟩

end SpectralMultiplicity.Raj
