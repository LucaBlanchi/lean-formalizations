module

public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace Matrices
open MeasureTheory
noncomputable section
variable {n : ℕ} (X : Fin (n+1) → Type*) [∀ i,MeasurableSpace (X i)]
def finitePiSplit : (∀ i,X i) ≃ᵐ X 0 × (∀ i : Fin n,X i.succ) where
  toFun x := (x 0,fun i => x i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by funext i;cases i using Fin.cases <;>rfl
  right_inv x := rfl
  measurable_toFun := (measurable_pi_apply 0).prodMk
    (Measurable.of_eval fun i => measurable_pi_apply i.succ)
  measurable_invFun := by
    apply Measurable.of_eval
    intro i
    cases i using Fin.cases with
    | zero => exact measurable_fst
    | succ i => exact (measurable_pi_apply i).comp measurable_snd
theorem finitePiSplit_preserving (μ : ∀ i,Measure (X i)) [∀ i,SigmaFinite (μ i)] :
    MeasurePreserving (finitePiSplit X) (Measure.pi μ) ((μ 0).prod (Measure.pi (fun i => μ i.succ))) := by
  convert! measurePreserving_piFinSuccAbove μ 0 using 1
end
end Matrices
