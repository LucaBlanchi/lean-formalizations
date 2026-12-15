module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section


/-! Periodization and unfolding over a fundamental cell (§2, Lemma 3). -/
namespace Matrices

open MeasureTheory
open scoped ENNReal

variable {E : Type*} [AddCommGroup E]

noncomputable def periodize (L : AddSubgroup E) (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∑' a : L, f (a.val + x)

theorem periodize_add (L : AddSubgroup E) (f : E → ℝ≥0∞) (x : E) (a : L) :
    periodize L f (x + a) = periodize L f x := by
  unfold periodize
  rw [← (Equiv.addRight a).tsum_eq (f := fun b : L => f (b.val + x))]
  exact tsum_congr fun b => by simp [add_assoc, add_comm x]

theorem periodize_vadd (L : AddSubgroup E) (f : E → ℝ≥0∞) (a : L) (x : E) :
    periodize L f (a +ᵥ x) = periodize L f x := by
  change periodize L f ((a : E) + x) = _
  rw [add_comm, periodize_add]

variable [MeasurableSpace E] [MeasurableAdd E] {f : E → ℝ≥0∞}

theorem measurable_periodize (L : AddSubgroup E) [Countable L] (hf : Measurable f) :
    Measurable (periodize L f) := by
  unfold periodize
  exact Measurable.tsum (fun a : L => hf.comp (measurable_const_add a.val))

theorem lintegral_periodize {L : AddSubgroup E} [Countable L]
    {μ : Measure E} [μ.IsAddLeftInvariant] {s : Set E}
    (hs : IsAddFundamentalDomain L s μ) (hf : Measurable f) :
    (∫⁻ x in s, periodize L f x ∂μ) = ∫⁻ x, f x ∂μ := by
  unfold periodize
  rw [hs.lintegral_eq_tsum'' f, lintegral_tsum]
  · rfl
  · intro a
    exact (hf.comp (measurable_const_add a.val)).aemeasurable

end Matrices
