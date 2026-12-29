module

public import Proofs.PowerSupport
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

theorem integral_update_pos (i : ι) (G : (ι → ℝ≥0) → ℝ)
    (hc : Continuous G) (hi : Integrable G (Measure.pi (fun _ : ι => μ)))
    (hp : ∀ w, 0 ≤ ∫ x, G (update w i x) ∂μ) :
    0 ≤ ∫ x, G x ∂Measure.pi (fun _ : ι => μ) := by
  let p := fun j : ι => j ≠ i
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ≥0) p
  let σ := Measure.pi (fun _ : {j // p j} => μ)
  let τ := Measure.pi (fun _ : {j // ¬p j} => μ)
  have he : MeasurePreserving e.symm (σ.prod τ) (Measure.pi (fun _ : ι => μ)) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p).symm
  have he' : Integrable (fun z => G (e.symm z)) (σ.prod τ) := he.integrable_comp_of_integrable hi
  rw [← he.integral_comp' G,integral_prod _ he']
  apply integral_nonneg
  intro x
  let w := e.symm (x,0)
  let j : {j // ¬p j} := ⟨i,by simp [p]⟩
  have hm : (fun y => e.symm (x,y)) = fun y => update w i (y j) := by
    funext y k
    change (Equiv.piEquivPiSubtypeProd p (fun _ => ℝ≥0)).symm (x,y) k =
      update ((Equiv.piEquivPiSubtypeProd p (fun _ => ℝ≥0)).symm (x,0)) i (y j) k
    by_cases hk : k=i
    · subst k
      rw [update_self,Equiv.piEquivPiSubtypeProd_symm_apply,dite_eq_right j.2]
    rw [update_of_ne hk,Equiv.piEquivPiSubtypeProd_symm_apply,
      Equiv.piEquivPiSubtypeProd_symm_apply,dite_eq_left (show p k from hk),dite_eq_left (show p k from hk)]
  have hme : AEStronglyMeasurable (fun z => G (update w i z)) μ := by
    apply Continuous.aestronglyMeasurable
    apply hc.comp
    refine continuous_pi fun l => ?_
    by_cases hl : l=i
    · subst l;simp;exact continuous_id
    simp [hl];exact continuous_const
  dsimp only
  simp_rw [show ∀ y, e.symm (x,y) = update w i (y j) from congrFun hm]
  exact (integral_comp_eval (μ:=fun _ : {j // ¬p j} => μ) (i:=j) hme).symm ▸ hp w

end ManovaMoments
