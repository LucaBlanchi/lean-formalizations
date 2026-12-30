module
public import Proofs.Raj.Series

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

lemma toLp_dense {X I : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] (π : Measure X) [IsFiniteMeasure π]
    (v : I → C(X,ℂ)) (h : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤) :
    (Submodule.span ℂ (Set.range (fun i => ContinuousMap.toLp 2 π ℂ (v i)))).topologicalClosure = ⊤ := by
  have H := (ContinuousMap.toLp_denseRange ℂ π ℂ (by simp : (2:ℝ≥0∞) ≠ ∞)).topologicalClosure_map_submodule h
  rw [Submodule.map_span, ← Set.range_comp] at H
  exact H

lemma total_series (hu : Realizes ρ q u) :
    (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← toLp_dense (chaos ρ q) _ span_fourier_closure_eq_top]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨_,series_letters hu i⟩

def wave (ρ : Measure Torus) [IsProbabilityMeasure ρ] (μ : Measure Shift)
    [IsProbabilityMeasure μ] (a : Word) : Lp ℂ 2 μ :=
  Complex.exp ((‖vec ρ a‖:ℂ)^2/2) • ContinuousMap.toLp 2 μ ℂ a.value

lemma total_waves :
    (Submodule.span ℂ (Set.range (wave ρ μ))).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← toLp_dense μ _ Word.dense]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  have h : wave ρ μ a ∈ Submodule.span ℂ (Set.range (wave ρ μ)) := Submodule.subset_span ⟨a,rfl⟩
  exact (Submodule.smul_mem_iff _ (Complex.exp_ne_zero _)).mp h

lemma wave_inner (h : Law ρ μ) (a b : Word) :
    inner ℂ (wave ρ μ a) (wave ρ μ b) = Complex.exp (⟪vec ρ a,vec ρ b⟫ : ℂ) := by
  have eq : vec ρ (Word.prod b (Word.star a)) = vec ρ b - vec ρ a := by
    simp [vec,poly,sub_eq_add_neg]
  rw [wave,wave,inner_smul_left,inner_smul_right,ContinuousMap.inner_toLp]
  change conj _ * (_ * (∫ x, (Word.prod b (Word.star a)).value x ∂μ)) = _
  rw [h,eq,← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [map_div₀,Complex.conj_ofReal,map_ofNat,← Complex.ofReal_pow,
    norm_sub_sq_real,real_inner_comm (vec ρ b)]
  push_cast
  ring

lemma equivalence (hu : Realizes ρ q u) (h : Law ρ μ) :
    ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (chaos ρ q), ∀ a, U (wave ρ μ a) = u a :=
  gram _ _ (fun a b => (wave_inner h a b).trans (series_inner hu a b).symm)
    total_waves (total_series hu)

end SpectralMultiplicity.Raj
