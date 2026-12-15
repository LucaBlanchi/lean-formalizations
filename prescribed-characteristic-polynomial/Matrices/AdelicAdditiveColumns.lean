module

public import Matrices.AdelicAdditiveArchPreserve
public import Matrices.AdelicAdditiveJoin
public import Matrices.AdelicAdditiveProductIntegral

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {A : Type*} [MeasurableSpace A] {n m : ℕ}

def additiveColumns (f : (Fin m → A) → ℝ≥0∞) (Y : Fin m → Fin n → A) : ℝ≥0∞ :=
  ∏ j, f (fun i => Y i j)

theorem additiveColumns_measurable {f : (Fin m → A) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (additiveColumns (n:=n) f) :=
  Finset.measurable_prod _ fun j _ => hf.comp (Measurable.of_eval fun i =>
    (measurable_pi_apply j).comp (measurable_pi_apply i))

theorem additiveColumns_lintegral (μ : Measure A) [SigmaFinite μ]
    {f : (Fin m → A) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, additiveColumns f y ∂additiveGrid (Fin m) (Fin n) μ) =
      (∫⁻ x, f x ∂Measure.pi (fun _ => μ)) ^ n := by
  let G (x : Fin n → Fin m → A) := ∏ j, f (x j)
  have hg : Measurable G := Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
  refine ((additive_transpose (Fin m) (Fin n) μ).lintegral_comp hg).trans ?_
  unfold G
  rw [additive_lintegral_pi (fun _ : Fin n => f) (fun _ => hf)]
  simp

theorem additive_cons_lintegral (μ : Measure A) [SigmaFinite μ]
    {f : (Fin (n+1) → Fin n → A) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Y, ∫⁻ u, f (Fin.cons u Y) ∂Measure.pi (fun _ => μ) ∂additiveGrid (Fin n) (Fin n) μ) =
      ∫⁻ X, f X ∂additiveGrid (Fin (n+1)) (Fin n) μ := by
  have he := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => Measure.pi (fun _ : Fin n => μ)) 0).symm
  have hh := he.lintegral_comp hf
  rw [← hh]
  erw [lintegral_prod_symm _ (hf.comp he.measurable).aemeasurable]
  simp only [Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove]
  rfl

end
end Matrices
