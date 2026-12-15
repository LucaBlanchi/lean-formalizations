module

public import Matrices.AdelicAdditiveThetaStep

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
local notation "A" => AdeleRing (𝓞 K) K
local notation "U" => blockUnipotent m A
local notation "φ" => algebraMap K A

theorem upperProduct_integral (g : ∀ p : UpperPair r, RectAdelic K (m p.val.1) (m p.val.2) → ℝ≥0∞)
    (hg : ∀ p, Measurable (g p)) :
    (∫⁻ u in adelicUnipotentCell K m, ∏ p, g p (unipotentToCoordinates m A u p)
      ∂adelicUnipotentHaar K m) =
    ∏ p, ∫⁻ x in adelicRectCell K (m p.val.1) (m p.val.2), g p x ∂rectHaar K (m p.val.1) (m p.val.2) := by
  let μ (p : UpperPair r) := rectHaar K (m p.val.1) (m p.val.2)
  let D (p : UpperPair r) := adelicRectCell K (m p.val.1) (m p.val.2)
  have hσ : ∀ p, SigmaFinite (μ p) := fun _ => adelicRectHaar_sigmaFinite _ _ _
  have hb : BorelSpace (UnipotentCoordinates m A) :=
    inferInstanceAs (BorelSpace (∀ p : UpperPair r, Fin (m p.val.1) → Fin (m p.val.2) → A))
  let e := unipotentCoordinatesHomeomorph m A
  have he : MeasurePreserving e (Measure.pi μ) (adelicUnipotentHaar K m) := ⟨e.continuous.measurable,rfl⟩
  have hp : e ⁻¹' adelicUnipotentCell K m = Set.univ.pi D := by
    ext x
    change (∀ p, unipotentToCoordinates m A (unipotentFromCoordinates m A x) p ∈ D p) ↔ _
    rw [show unipotentToCoordinates m A (unipotentFromCoordinates m A x) = x from
      (unipotentCoordinatesEquiv m A).left_inv x]
    simp only [Set.mem_pi,Set.mem_univ,forall_const]
  have hr := he.restrict_preimage (adelicUnipotentCell_measurable K m)
  rw [hp,Measure.restrict_pi_pi] at hr
  rw [← hr.lintegral_comp_emb e.measurableEmbedding]
  have hσ' : ∀ p : UpperPair r, SigmaFinite ((μ p).restrict (D p)) := fun _ => by infer_instance
  refine Eq.trans ?_ (@lintegral_finite_prod _ _ _ _ _ hσ' g hg)
  apply lintegral_congr
  intro x
  simp only [show unipotentToCoordinates m A (e x) = x from (unipotentCoordinatesEquiv m A).left_inv x]

theorem upperProduct_measurable (g : ∀ p : UpperPair r, RectAdelic K (m p.val.1) (m p.val.2) → ℝ≥0∞)
    (hg : ∀ p, Measurable (g p)) :
    Measurable (fun u : U => ∏ p, g p (unipotentToCoordinates m A u p)) := by
  have hb : BorelSpace (UnipotentCoordinates m A) :=
    inferInstanceAs (BorelSpace (∀ p : UpperPair r, Fin (m p.val.1) → Fin (m p.val.2) → A))
  exact Finset.measurable_prod _ fun p _ => (hg p).comp ((measurable_pi_apply p).comp
    (unipotentToCoordinates_continuous m A).measurable)

end
end Matrices.Prescribed
