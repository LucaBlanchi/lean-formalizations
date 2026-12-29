module
public import Proofs.Orthogonal
@[expose] public section
noncomputable section
namespace SimplexRemoval.Stone
open Filter Topology MeasureTheory MeasurableSpace Set Box
open scoped BigOperators ENNReal
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Ultrafilter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {S : Finset J}
open scoped symmDiff
variable {μ ν : Measure (Space J X)} [IsProbabilityMeasure μ]


variable {q : ∀ n, (J → X n) → ℝ} {M : ℝ} [IsProbabilityMeasure ν]

omit [∀ n, Nonempty (X n)] [IsProbabilityMeasure ν] in
theorem Law.clopen (h : Law F q ν) {B} (b : IsClopen B) :
    Tendsto (fun n => 𝔼 x, q n x * checkFn B n x) (F : Filter ℕ) (𝓝 (ν.real B)) := by
  have t := h (hit B) (b.continuous_indicator continuous_const)
  rw [hit,integral_indicator b.1.measurableSet,setIntegral_const,smul_eq_mul,mul_one] at t
  exact t

omit [Fintype J] [DecidableEq J] [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] in
theorem extend_ac (p : 0 ≤ M) (d : ∀ B ∈ cys X S, ν.real B ≤ M * μ.real B) :
    LocalAC μ ν (fieldOf X S) := by
  intro D hd hz
  have z := (measureReal_eq_zero_iff (measure_ne_top μ D)).mpr hz
  have a := bound X S _ hd
  apply (measureReal_eq_zero_iff (measure_ne_top ν D)).mp
  by_contra ne
  have u := lt_of_le_of_ne measureReal_nonneg (Ne.symm ne)
  have pm : 0 < M+1 := by positivity
  obtain ⟨B,hb,hs⟩ := approx_set (μ+ν) hd (div_pos u pm)
  rw [measureReal_add_apply,div_eq_mul_inv,← div_eq_mul_inv,lt_div_iff₀ pm] at hs
  have k := hb.1.1.measurableSet
  have t := (abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff (μ:=μ)
    k.nullMeasurableSet a.nullMeasurableSet)).2
  have r := (abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff (μ:=ν)
    k.nullMeasurableSet a.nullMeasurableSet)).1
  rw [z,sub_zero] at t
  have av := (d B hb).trans (mul_le_mul_of_nonneg_left t p)
  nlinarith [show 0 ≤ μ.real (B ∆ D) from measureReal_nonneg,
    mul_nonneg p (show 0 ≤ ν.real (B ∆ D) from measureReal_nonneg)]

theorem dominate (l : LinearForms (F : Filter ℕ) m) (h : ProductLaw F m μ)
    (k : Law F q ν) (p : 0 ≤ M)
    (dom : ∀ n, ∀ g : (J → X n) → ℝ, Face i g → (∀ x, 0 ≤ g x) →
      (𝔼 x, q n x * g x) ≤ M * 𝔼 x, m n i x * g x) :
    LocalAC μ ν (fieldOf X (Finset.univ.erase i)) := by
  apply extend_ac p
  intro B b
  have e (n) := (check_away b n).face (Finset.notMem_erase i _)
  have t := (Law.clopen h b.1).sub (marginal_error l i (checkFn B) e (fun n => bit_bdd (check_bit B n)))
  simp only [sub_sub_cancel,sub_zero] at t
  exact le_of_tendsto_of_tendsto (k.clopen b.1) (t.const_mul M)
    (Eventually.of_forall fun n => dom n _ (e n) fun _ => hit_nonneg _ _)
end SimplexRemoval.Stone
