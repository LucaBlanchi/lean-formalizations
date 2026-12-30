module
public import Proofs.Raj.Moments

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate

abbrev PairSpace := Circle × Circle
def ch (a : ℤ × ℤ) : C(PairSpace,ℂ) := ⟨char a.1 a.2, char_cont _ _⟩

lemma char_zero : ch (0,0) = 1 := by ext1 z; simp [ch,char]
lemma char_add (a b : ℤ × ℤ) : ch (a+b) = ch a * ch b := by
  ext1 z
  simp [ch,char,zpow_add₀ (Circle.coe_ne_zero _)]
  ring
lemma char_neg (a : ℤ × ℤ) : ch (-a) = star (ch a) := by
  ext1 z
  change (z.1:ℂ)^(-a.1) * (z.2:ℂ)^(-a.2) = conj ((z.1:ℂ)^a.1 * (z.2:ℂ)^a.2)
  rw [map_mul,map_zpow₀,map_zpow₀,← Circle.coe_inv_eq_conj,← Circle.coe_inv_eq_conj,
    Circle.coe_inv,Circle.coe_inv,inv_zpow,inv_zpow,zpow_neg,zpow_neg]

def charAlg : StarSubalgebra ℂ C(PairSpace,ℂ) where
  carrier := Submodule.span ℂ (Set.range ch)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  one_mem' := Submodule.subset_span ⟨(0,0),char_zero⟩
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0,0),char_zero⟩)
  mul_mem' := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem f h =>
      obtain ⟨a,rfl⟩ := h
      induction hy using Submodule.span_induction with
      | mem g h =>
        obtain ⟨b,rfl⟩ := h
        exact Submodule.subset_span ⟨a+b,char_add _ _⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ hf hg => rw [mul_add]; exact Submodule.add_mem _ hf hg
      | smul _ _ _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hf
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ hf hg => rw [add_mul]; exact Submodule.add_mem _ hf hg
    | smul _ _ _ hf => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hf
  star_mem' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g h =>
      obtain ⟨b,rfl⟩ := h
      exact Submodule.subset_span ⟨-b,char_neg _⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hf hg => rw [star_add]; exact Submodule.add_mem _ hf hg
    | smul _ _ _ hf => rw [star_smul]; exact Submodule.smul_mem _ _ hf

lemma char_dense : (Submodule.span ℂ (Set.range ch)).topologicalClosure = ⊤ := by

  have H : charAlg.SeparatesPoints := by
    intro x y h
    by_cases h1 : x.1 = y.1
    · refine ⟨_,⟨ch (0,1),Submodule.subset_span ⟨_,rfl⟩,rfl⟩,?_⟩
      simp [ch,char]
      exact fun he => h (Prod.ext h1 (Circle.coe_injective he))
    · refine ⟨_,⟨ch (1,0),Submodule.subset_span ⟨_,rfl⟩,rfl⟩,?_⟩
      simp [ch,char]
      exact fun he => h1 (Circle.coe_injective he)
  exact congrArg (fun A : StarSubalgebra ℂ C(PairSpace,ℂ) => A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ H)

variable {μ ν : Measure PairSpace} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
lemma pair_cont (μ : Measure PairSpace) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(PairSpace,ℂ) => ∫ x, f x ∂μ) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  rw [← integral_sub (ci μ f) (ci μ g)]
  simpa using norm_integral_le_of_norm_le_const
    (μ:=μ) (ae_of_all _ fun x => (f-g).norm_coe_le_norm x)

lemma pair_unique (h : ∀ a : ℤ × ℤ, (∫ x, ch a x ∂μ) = ∫ x, ch a x ∂ν) : μ = ν := by
  let A := {f : C(PairSpace,ℂ) | (∫ x, f x ∂μ) = ∫ x, f x ∂ν}
  have hc : IsClosed A := isClosed_eq (pair_cont μ) (pair_cont ν)
  have he (f : C(PairSpace,ℂ)) (hf : f ∈ Submodule.span ℂ (Set.range ch)) : f ∈ A := by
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
  let g : C(PairSpace,ℂ) := ⟨fun x => f x,by fun_prop⟩
  have H : g ∈ (Submodule.span ℂ (Set.range ch)).topologicalClosure := by rw [char_dense]; trivial
  have hg : g ∈ A := closure_minimal (fun x hx => he x hx) hc H
  exact Complex.ofReal_injective (by rw [← integral_complex_ofReal,← integral_complex_ofReal];exact hg)

end SpectralMultiplicity.Raj
