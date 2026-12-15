module

public import Matrices.QRInvariantStep
public import Matrices.QRTailInvariant
public import Matrices.QRIntegral

@[expose] public section


/-! Recursive QR integration without angular variables for invariant integrands. -/
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal

noncomputable def qrDirection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 0 < finrank ℝ E) : sphere (0 : E) 1 := by
  have : Nontrivial E := nontrivial_of_finrank_pos hd
  exact Classical.choice (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort

/-- Only the angular masses remain. Outside the range k ≤ dim E the integral is set to zero
when recursion reaches a positive number of columns in the zero space. -/
noncomputable def qrInvariantIntegral (k : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : (Fin k → E) → ℝ≥0∞) : ℝ≥0∞ :=
  match k with
  | 0 => F Fin.elim0
  | k+1 =>
    if hd : 0 < finrank ℝ E then
      let u := qrDirection E hd
      (finrank ℝ E : ℝ≥0∞) * volume (ball (0 : E) 1) *
        ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (finrank ℝ E - 1)) *
          ∫⁻ c : Fin k → ℝ, qrInvariantIntegral k (ℝ ∙ u.val)ᗮ (fun w =>
            F (Fin.cons (a • u.val) (fun j => c j • u.val + (w j : E))))
    else 0
termination_by structural k

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℕ}

theorem qrInvariantIntegral_eq_lintegral {F : (Fin k → E) → ℝ≥0∞}
    (hk : k ≤ finrank ℝ E) (hF : Measurable F)
    (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) v, F (e ∘ v) = F v) :
    qrInvariantIntegral k E F = ∫⁻ v, F v := by
  induction k generalizing E with
  | zero =>
    rw [qrInvariantIntegral, Measure.volume_pi_eq_dirac (α := fun _ : Fin 0 => E) Fin.elim0,
      lintegral_dirac]
  | succ k ih =>
    have hd : 0 < finrank ℝ E := by omega
    let u := qrDirection E hd
    have he := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere u)] at he
    have hdim : k ≤ finrank ℝ (ℝ ∙ u.val)ᗮ := by omega
    rw [qrInvariantIntegral, dite_eq_left hd, qr_invariant_step u hF hinv]
    dsimp only
    congr 1
    apply lintegral_congr
    intro a
    congr 1
    apply lintegral_congr
    intro c
    exact ih hdim (hF.comp (measurable_qr_tail u a (fun j => unitLine u (c j))))
      (qr_tail_invariant hinv u a c)

end Matrices
