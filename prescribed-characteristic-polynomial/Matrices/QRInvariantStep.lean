module

public import Matrices.AngularInvariant
public import Matrices.UnitLineMeasure

@[expose] public section


/-! Fixing the first QR direction for functions invariant under left orthogonal action. -/
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℕ}
    {F : (Fin (k+1) → E) → ℝ≥0∞}

/-- Simultaneous changes of orthonormal coordinates in the tail preserve the marginal. -/
theorem qr_marginal_invariant (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) v, F (e ∘ v) = F v)
    (e : E ≃ₗᵢ[ℝ] E) (x : E) :
    (∫⁻ v : Fin k → E, F (Fin.cons (e x) v)) = ∫⁻ v : Fin k → E, F (Fin.cons x v) := by
  let T : (Fin k → E) ≃ᵐ (Fin k → E) :=
    MeasurableEquiv.piCongrRight (fun _ => e.toHomeomorph.toMeasurableEquiv)
  have ht : MeasurePreserving T :=
    volume_preserving_pi (α' := fun _ => E) (β' := fun _ => E) (fun _ => e.measurePreserving)
  rw [ht.lintegral_map_equiv _ T]
  apply lintegral_congr
  intro v
  have he : (Fin.cons (e x) (T v) : Fin (k+1) → E) = e ∘ Fin.cons x v := by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ i => simp only [Function.comp_apply, Fin.cons_succ]; rfl
  rw [he, hinv]

theorem qr_invariant_step (u : sphere (0 : E) 1) (hF : Measurable F)
    (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) v, F (e ∘ v) = F v) :
    (∫⁻ v, F v) = (finrank ℝ E : ℝ≥0∞) * volume (ball (0 : E) 1) *
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (finrank ℝ E - 1)) *
        ∫⁻ c : Fin k → ℝ, ∫⁻ w : Fin k → (ℝ ∙ u.val)ᗮ,
          F (Fin.cons (a • u.val) (fun j => c j • u.val + (w j : E))) := by
  have : Nontrivial E := ⟨u.val, 0, ne_zero_of_mem_unit_sphere u⟩
  let g := fun p : E × (Fin k → E) => F (Fin.cons p.1 p.2)
  let G := fun x => ∫⁻ v, g (x,v)
  have hg : Measurable g := hF.comp volume_preserving_cons.measurable
  have hG : Measurable G := hg.lintegral_prod_right'
  have he (x : E) : G x = G (‖x‖ • u.val) := by
    apply invariant_eq_of_norm_eq (F := G) (qr_marginal_invariant hinv)
    simp [norm_smul, norm_eq_of_mem_sphere u]
  calc
    _ = ∫⁻ p, g p := (volume_preserving_cons.lintegral_comp hF).symm
    _ = ∫⁻ x, G x := lintegral_prod g hg.aemeasurable
    _ = ∫⁻ x : E, G (‖x‖ • u.val) := lintegral_congr he
    _ = _ := by
      have hm : Measurable (fun a : ℝ => G (a • u.val)) :=
        hG.comp (measurable_id.smul measurable_const)
      rw [lintegral_norm_addHaar volume hm]
      congr 1
      apply lintegral_congr
      intro a
      congr 1
      unfold G
      rw [lintegral_orthogonal_columns (ℝ ∙ u.val)
        (G := fun v => g (a • u.val,v)) (hg.comp measurable_prodMk_left), lintegral_unitLine_pi]
      rfl

end Matrices
