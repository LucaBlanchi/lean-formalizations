module

public import Matrices.DoubleAverage
public import Matrices.PeriodicCell
public import Matrices.PeriodicPullback
public import Matrices.Periodize

@[expose] public section


open MeasureTheory
open scoped ENNReal
namespace Matrices

/-- Lemma 3, averaging identity. Translating first in the domain and
then in the range avoids identifying the induced map of tori. -/
theorem fiber_average {E P : Type*} [NormedAddCommGroup E] [NormedAddCommGroup P]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace P] [BorelSpace P]
    [SecondCountableTopology E] [SecondCountableTopology P]
    {μ : Measure E} {ν : Measure P} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    [SFinite μ] [SFinite ν]
    {Γ : AddSubgroup E} {L : AddSubgroup P} [Countable Γ] [Countable L]
    {s : Set E} {t : Set P} (hs : IsAddFundamentalDomain Γ s μ)
    (ht : IsAddFundamentalDomain L t ν) (F : E →+ P) (hF : Measurable F)
    (hsur : Function.Surjective F) (hL : ∀ a ∈ Γ, F a ∈ L)
    {f : P → ℝ≥0∞} (hf : Measurable f) :
    ν t * (∫⁻ x in s, periodize L f (F x) ∂μ) = μ s * ∫⁻ y, f y ∂ν := by
  let g : E × P → ℝ≥0∞ := fun z => periodize L f (F z.1 + z.2)
  have hg : Measurable g := (measurable_periodize L hf).comp
    ((hF.comp measurable_fst).add measurable_snd)
  have hp (a : P) (ha : a ∈ L) (y : P) : periodize L f (a + y) = periodize L f y := by
    rw [add_comm]
    exact periodize_add L f y ⟨a,ha⟩
  have ha (w : P) : (∫⁻ x in s, g (x,w) ∂μ) = ∫⁻ x in s, periodize L f (F x) ∂μ := by
    obtain ⟨v,rfl⟩ := hsur w
    have hh := periodic_pullback F hL _ hp 0
    simp only [add_zero] at hh
    have he := periodic_cell_translate hs (fun x => periodize L f (F x))
      (fun a x => hh a a.property x) v
    simpa only [g, map_add, add_comm (F v)] using he
  have hb (x : E) : (∫⁻ w in t, g (x,w) ∂ν) = ∫⁻ y, f y ∂ν := by
    exact (periodic_cell_translate ht (periodize L f)
      (fun a => hp a a.property) (F x)).trans (lintegral_periodize ht hf)
  simpa only [Measure.restrict_apply_univ] using double_average hg ha hb
end Matrices
