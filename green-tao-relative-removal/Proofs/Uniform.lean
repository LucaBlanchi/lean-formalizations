module
public import Proofs.Limit
@[expose] public section
noncomputable section
namespace SimplexRemoval.Stone
open Filter Topology MeasureTheory MeasurableSpace Set Box
open scoped BigOperators ENNReal
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Ultrafilter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {S : Finset J}
open scoped symmDiff
variable {μ ν : Measure (Space J X)} [IsProbabilityMeasure μ]


def Near {Y : Type} [Fintype Y] (m : Family J Y) (ε : ℝ) :=
  (∀ i x, 0 ≤ m i x) ∧ (∀ i, Face i (m i)) ∧ ∀ P : Pattern J, Valid P → |val P m - 1| < ε

/-- Uniform two-measure bound, including the tolerance in the linear forms estimates. -/
theorem uniform (J : Type) [Fintype J] [DecidableEq J] {M : ℝ} (p : 0 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Y : Type) [Fintype Y] [Nonempty Y] (m A : Family J Y)
      (q : (J → Y) → ℝ), Near m ε → Supported m A q M → ε ≤ simplex m A := by
  by_contra neg
  have bad (n : ℕ) : ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (m A : Family J Y)
      (q : (J → Y) → ℝ), Near m (1/(n+1:ℝ)) ∧ Supported m A q M ∧ simplex m A < 1/(n+1:ℝ) := by
    by_contra ne
    apply neg
    refine ⟨1/(n+1:ℝ),by positivity,?_⟩
    intro Y t u m A q e s
    exact le_of_not_gt fun h => ne ⟨Y,t,u,m,A,q,e,s,h⟩
  choose Y t u m A q e s z using bad
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  have r : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) (F : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have l : LinearForms (F : Filter ℕ) m := by
    refine ⟨fun n => (e n).1,fun n => (e n).2.1,fun P hp => ?_⟩
    refine Metric.tendsto_nhds.mpr fun δ pd => ?_
    filter_upwards [r.eventually (gt_mem_nhds pd)] with n hn
    rw [Real.dist_eq]
    exact ((e n).2.2 P hp).trans hn
  obtain ⟨w,pw,wlim⟩ := limit_pos l p s
  exact pw.not_ge (le_of_tendsto_of_tendsto wlim r (Eventually.of_forall fun n => (z n).le))

omit [∀ n, Nonempty (X n)] in
theorem eventually_near (l : LinearForms atTop m) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, Near (m n) ε := by
  have e : ∀ᶠ n in atTop, ∀ P : Pattern J, Valid P → |val P (m n) - 1| < ε := by
    refine eventually_all.mpr fun P => ?_
    by_cases h : Valid P
    · filter_upwards [Metric.tendsto_nhds.mp (l.lin P h) ε p] with n hn _
      exact Real.dist_eq _ _ ▸ hn
    exact Eventually.of_forall (fun n r => False.elim (h r))
  exact e.mono fun n a => ⟨l.nn n,l.face n,a⟩

end SimplexRemoval.Stone
