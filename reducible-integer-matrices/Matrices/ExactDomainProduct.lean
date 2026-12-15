module

public import Matrices.ExactGroupDomain
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace Matrices
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
variable {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i,Group (G i)]
    (Γ : ∀ i,Subgroup (G i)) (D : ∀ i,Set (G i))
omit [Fintype ι] in
theorem productDomain_exact (hD : ∀ i,∀ x : G i,∃! a : Γ i,a.val*x ∈ D i) :
    ∀ x : ∀ i,G i,∃! a : Subgroup.pi univ Γ,a.val*x ∈ pi univ D := by
  intro x
  choose a ha hu using fun i => hD i (x i)
  let γ : Subgroup.pi univ Γ := ⟨fun i => (a i).val,fun i _ => (a i).property⟩
  refine ⟨γ,fun i _ => ha i,?_⟩
  intro δ hδ
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (hu i ⟨δ.val i,δ.property i (mem_univ _)⟩ (hδ i (mem_univ _)))
variable [∀ i,Countable (Γ i)]
instance productDomain_countable : Countable (Subgroup.pi univ Γ) := by
  let f (x : Subgroup.pi univ Γ) (i : ι) : Γ i := ⟨x.val i,x.property i (mem_univ _)⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  exact hf.countable
variable [∀ i,MeasurableSpace (G i)] [∀ i,MeasurableMul (G i)]
    (μ : ∀ i,Measure (G i)) [∀ i,SigmaFinite (μ i)] [∀ i,(μ i).IsMulLeftInvariant]
omit [∀ i,Countable (Γ i)] [∀ i,MeasurableMul (G i)] [∀ i,SigmaFinite (μ i)]
    [∀ i,(μ i).IsMulLeftInvariant] in
theorem productDomain_fundamental (hD : ∀ i,∀ x : G i,∃! a : Γ i,a.val*x ∈ D i)
    (hm : ∀ i,MeasurableSet (D i)) :
    IsFundamentalDomain (Subgroup.pi univ Γ) (pi univ D) (Measure.pi μ) :=
  IsFundamentalDomain.mk' (MeasurableSet.univ_pi hm).nullMeasurableSet (productDomain_exact Γ D hD)
theorem productDomain_periodization (hD : ∀ i,∀ x : G i,∃! a : Γ i,a.val*x ∈ D i)
    (hm : ∀ i,MeasurableSet (D i)) (f : (∀ i,G i) → ℝ≥0∞) :
    ∫⁻ x,f x ∂Measure.pi μ = ∑' a : Subgroup.pi univ Γ,
      ∫⁻ x in pi univ D,f (a.val*x) ∂Measure.pi μ :=
  (productDomain_fundamental Γ D μ hD hm).lintegral_eq_tsum'' f
end
end Matrices
