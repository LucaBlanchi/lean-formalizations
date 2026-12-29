module
public import Proofs.Tests
@[expose] public section
noncomputable section
namespace SimplexRemoval.Stone
open Filter Topology MeasureTheory MeasurableSpace Set Box
open scoped BigOperators ENNReal
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Ultrafilter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {S : Finset J}
open scoped symmDiff
variable {μ ν : Measure (Space J X)} [IsProbabilityMeasure μ]


abbrev ProductLaw (F : Ultrafilter ℕ) (m : ∀ n, Family J (X n)) (μ : Measure (Space J X)) :=
  Law F (fun n x => ∏ j, m n j x) μ

omit [∀ n, Nonempty (X n)] [IsProbabilityMeasure μ] in
theorem test (h : ProductLaw F m μ) {a : Space J X → ℝ} (c : Continuous a)
    {B : Set (Space J X)} (b : IsClopen B) :
    Tendsto (fun n => observe (m n) (fun x => a (point n x) * checkFn B n x))
      (F : Filter ℕ) (𝓝 (∫ x in B, a x ∂μ)) := by
  have t := h (a * hit B) (c.mul (b.continuous_indicator continuous_const))
  rw [show a * hit B = B.indicator a by rw [mul_comm,hit_mul], integral_indicator b.1.measurableSet] at t
  rw [← hit_mul, mul_comm (hit B)] at t
  exact t

omit [IsProbabilityMeasure μ] in
theorem witness (l : LinearForms (F : Filter ℕ) m) (h : ProductLaw F m μ)
    (s : S ⊆ Finset.univ.erase i) {c : ℝ} (p : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ g, Simple S g → ∀ B ∈ checks X S, c < |∫ x in B, g x ∂μ| →
      ∃ D, MeasurableSet[lower (fieldOf X) S] D ∧ d ≤ |∫ x in D, g x ∂μ| := by
  let d := min (c/2/2) (threshold S.card c / 2)
  have pd := threshold_pos p S.card
  refine ⟨d,lt_min (by positivity) (by positivity),?_⟩
  intro g a B b u
  let v (n) (x : J → X n) := g (point n x)
  have e : ∀ n, Bdd (v n) := fun _ _ => a.2.1 _
  have y : ∀ᶠ n in (F : Filter ℕ), c ≤ |observe (m n) (fun x => v n x * checkFn B n x)| := ((test h a.1 b.2.1).abs.eventually (lt_mem_nhds u)).mono
    (fun _ z => le_of_lt z)
  have w : ∃ t : ∀ n, (J → X n) → ℝ, (∀ n, Lower S (t n)) ∧
      ∀ᶠ n in (F : Filter ℕ), d ≤ |observe (m n) (fun x => v n x * t n x)| := by
    by_cases q : S = Finset.univ.erase i
    · subst S
      obtain ⟨t,tv,tx⟩ := top_inverse l p a.2.2 e b.2.2.1 y
      exact ⟨t,tv,tx.mono fun _ z => (min_le_right _ _).trans z⟩
    have sc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨s,q⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at sc
    have sm : S.card+1 < Fintype.card J := by omega
    obtain ⟨t,tv,tx⟩ := low_inverse l p sm a.2.2 e b.2.2.1 (b.2.2.2 sm) y
    exact ⟨t,tv,tx.mono fun _ z => (min_le_left _ _).trans z⟩
  obtain ⟨t,tv,tx⟩ := w
  obtain ⟨D,md,cd,td⟩ := lower_event tv
  refine ⟨D,md,ge_of_tendsto (test h a.1 cd).abs ?_⟩
  simpa only [td] using tx

end SimplexRemoval.Stone
