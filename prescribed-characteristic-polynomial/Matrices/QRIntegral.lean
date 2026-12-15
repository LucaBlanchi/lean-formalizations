module

public import Matrices.QRColumnStep

@[expose] public section


/-! Recursive polar decomposition of a rectangular family of columns. -/
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal

/-- At each step the remaining columns are integrated in a space of dimension one less. -/
noncomputable def qrIntegral (k : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : (Fin k → E) → ℝ≥0∞) : ℝ≥0∞ :=
  match k with
  | 0 => F Fin.elim0
  | k+1 => ∫⁻ u : sphere (0 : E) 1,
      (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (finrank ℝ E - 1)) *
        ∫⁻ t : Fin k → ℝ ∙ u.val,
          qrIntegral k (ℝ ∙ u.val)ᗮ (fun w =>
            F (Fin.cons (a • u.val) (fun j => (t j : E) + (w j : E)))))
      ∂(volume : Measure E).toSphere
termination_by structural k

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℕ}

theorem measurable_qr_tail (u : sphere (0 : E) 1) (a : ℝ) (t : Fin k → ℝ ∙ u.val) :
    Measurable (fun w : Fin k → (ℝ ∙ u.val)ᗮ =>
      (Fin.cons (a • u.val) (fun j => (t j : E) + (w j : E)) : Fin (k+1) → E)) :=
  volume_preserving_cons.measurable.comp (measurable_const.prodMk
    (Measurable.of_eval fun j => measurable_const.add
      (measurable_subtype_coe.comp (measurable_pi_apply j))))

theorem qrIntegral_eq_lintegral {F : (Fin k → E) → ℝ≥0∞}
    (hk : k ≤ finrank ℝ E) (hF : Measurable F) :
    qrIntegral k E F = ∫⁻ v, F v := by
  induction k generalizing E with
  | zero =>
    rw [qrIntegral, Measure.volume_pi_eq_dirac (α := fun _ : Fin 0 => E) Fin.elim0,
      lintegral_dirac]
  | succ k ih =>
    have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
    rw [qrIntegral, qr_column_step hF]
    apply lintegral_congr
    intro u
    have he := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere u)] at he
    have hdim : k ≤ finrank ℝ (ℝ ∙ u.val)ᗮ := by omega
    apply lintegral_congr
    intro a
    apply congrArg (_ * ·)
    apply lintegral_congr
    intro t
    exact ih hdim (hF.comp (measurable_qr_tail u a t))

end Matrices
