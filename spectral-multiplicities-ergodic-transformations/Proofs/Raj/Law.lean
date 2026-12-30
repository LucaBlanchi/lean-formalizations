module
public import Proofs.Raj.Gaussian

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

lemma ci {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : C(X,ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma int_cont (μ : Measure Shift) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(Shift,ℂ) => ∫ x, f x ∂μ) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  rw [← integral_sub (ci μ f) (ci μ g)]
  simpa using norm_integral_le_of_norm_le_const
    (μ:=μ) (ae_of_all _ fun x => (f-g).norm_coe_le_norm x)

lemma same_law (h : ∀ a : Word, (∫ x, a.value x ∂μ) = ∫ x, a.value x ∂ν) : μ = ν := by
  let A := {f : C(Shift,ℂ) | (∫ x, f x ∂μ) = ∫ x, f x ∂ν}
  have hc : IsClosed A := isClosed_eq (int_cont μ) (int_cont ν)
  have he (f : C(Shift,ℂ)) (hf : f ∈ Submodule.span ℂ (Set.range value)) : f ∈ A := by
    induction hf using Submodule.span_induction with
    | mem g h' => obtain ⟨a,rfl⟩ := h'; exact h a
    | zero => simp [A]
    | add f g _ _ h1 h2 =>
      simp only [A,Set.mem_ofPred,ContinuousMap.add_apply] at *
      rw [integral_add (ci _ _) (ci _ _),integral_add (ci _ _) (ci _ _),h1,h2]
    | smul a f _ h1 =>
      simp only [A,Set.mem_ofPred,ContinuousMap.smul_apply,integral_smul] at *
      rw [h1]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(Shift,ℂ) := ⟨fun x => f x,by fun_prop⟩
  have H : g ∈ (Submodule.span ℂ (Set.range value)).topologicalClosure := by rw [Word.dense]; trivial
  have hg : g ∈ A := closure_minimal (fun x hx => he x hx) hc H
  exact Complex.ofReal_injective (by rw [← integral_complex_ofReal,← integral_complex_ofReal];exact hg)

def vec (ρ : Measure Torus) [IsProbabilityMeasure ρ] (a : Word) : Lp ℂ 2 ρ :=
  ContinuousMap.toLp 2 ρ ℂ a.poly

def Law (ρ : Measure Torus) [IsProbabilityMeasure ρ] (μ : Measure Shift) : Prop :=
  ∀ a : Word, (∫ x, a.value x ∂μ) = Complex.exp (-(‖vec ρ a‖:ℂ)^2/2)

lemma has_law (ρ : Measure Torus) [IsProbabilityMeasure ρ] :
    ∃ μ : Measure Shift, IsProbabilityMeasure μ ∧ Law ρ μ := by
  let v (i : ℤ) := vec ρ (letter i)
  obtain ⟨μ,hμ⟩ := realization v
  refine ⟨μ,by infer_instance,fun a => ?_⟩
  have h : eval v a = vec ρ a := by
    induction a <;> first | rfl | simp [eval,vec,poly, *]
  rw [hμ,h]

lemma moved_norm (a : Word) (n : ℤ) : ‖vec ρ (moved n a)‖ = ‖vec ρ a‖ := by
  suffices h : inner ℂ (vec ρ (moved n a)) (vec ρ (moved n a)) =
      inner ℂ (vec ρ a) (vec ρ a) by
    simp only [inner_self_eq_norm_sq_to_K] at h
    norm_cast at h
    nlinarith [norm_nonneg (vec ρ a),norm_nonneg (vec ρ (moved n a))]
  rw [vec,vec,ContinuousMap.inner_toLp,ContinuousMap.inner_toLp]
  apply integral_congr_ae
  filter_upwards with x
  simp only [moved_poly,map_mul]
  calc
    _ = (fourier n x * conj (fourier n x)) * (a.poly x * conj (a.poly x)) := by ring
    _ = _ := by simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma invariant (h : Law ρ μ) (n : ℤ) : MeasurePreserving (rotate n) μ μ := by
  have hm := (cont_rotate n).measurable
  refine ⟨hm,?_⟩
  have : IsProbabilityMeasure (μ.map (rotate n)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply same_law
  intro a
  rw [integral_map hm.aemeasurable a.value.continuous.aestronglyMeasurable]
  simp_rw [← moved_value]
  rw [h,h,moved_norm]

end SpectralMultiplicity.Raj
