module

public import Matrices.LIntegralFiniteProduct

@[expose] public section

namespace Matrices
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- Successive integration of adjacent kernels with uniform one-sided bounds. -/
theorem lintegral_adjacent_prod {r : ℕ} {X : Fin (r+1) → Type*}
    [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (F : ∀ i : Fin r, X i.castSucc → X i.succ → ℝ≥0∞) (C : Fin (r+1) → ℝ≥0∞)
    (hf : ∀ i, Measurable (Function.uncurry (F i)))
    (hb : ∀ i, ∀ᵐ y ∂μ i.succ, ∫⁻ x, F i x y ∂μ i.castSucc ≤ C i.castSucc)
    (hl : μ (Fin.last r) Set.univ ≤ C (Fin.last r)) :
    ∫⁻ x, ∏ i : Fin r, F i (x i.castSucc) (x i.succ) ∂Measure.pi μ ≤ ∏ i, C i := by
  induction r with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul,
      Measure.pi_univ, Fin.prod_univ_succ, mul_one]
    exact hl
  | succ r ih =>
    let Y := ∀ j : Fin (r+1), X j.succ
    let ν := Measure.pi (fun j : Fin (r+1) => μ j.succ)
    let G : Y → ℝ≥0∞ := fun x => ∏ i : Fin r, F i.succ (x i.castSucc) (x i.succ)
    have hg : Measurable G :=
      Finset.measurable_prod _ fun i _ =>
        (hf i.succ).comp (f := fun x : Y => (x i.castSucc, x i.succ)) ((measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ))
    have hrec : ∫⁻ x, G x ∂ν ≤ ∏ i : Fin (r+1), C i.succ :=
      ih (fun i => μ i.succ) (fun i => F i.succ) (fun i => C i.succ)
        (fun i => hf i.succ) (fun i => hb i.succ) hl
    have hm : Measurable (fun z : X 0 × Y => F 0 z.1 (z.2 0) * G z.2) :=
      ((hf 0).comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).mul
        (hg.comp measurable_snd)
    calc
      _ = ∫⁻ z : X 0 × Y, F 0 z.1 (z.2 0) * G z.2 ∂(μ 0).prod ν := by
        rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _)]
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
          Fin.prod_univ_succ,Fin.insertNth_zero]
        simp only [Fin.zero_succAbove]
        apply lintegral_congr
        intro z
        rfl
      _ ≤ C 0 * (∫⁻ x, G x ∂ν) := by
        rw [lintegral_prod_symm _ hm.aemeasurable,← lintegral_const_mul _ hg]
        apply lintegral_mono_ae
        have ht : ∀ᵐ y ∂ν, ∫⁻ x, F 0 x (y 0) ∂μ 0 ≤ C 0 :=
          (Measure.tendsto_eval_ae_ae (μ := fun j : Fin (r+1) => μ j.succ) (i := 0)).eventually (hb 0)
        filter_upwards [ht] with y hy
        have hmy : Measurable (fun x : X 0 => F 0 x (y 0)) := (hf 0).comp (f := fun x => (x,y 0)) (measurable_id.prodMk measurable_const)
        rw [lintegral_mul_const _ hmy]
        exact mul_le_mul_left hy _
      _ ≤ _ := by
        rw [Fin.prod_univ_succ]
        exact mul_le_mul_right hrec _

theorem setLIntegral_adjacent_prod {r : ℕ} {X : Fin (r+1) → Type*}
    [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (S : ∀ i, Set (X i)) (hs : ∀ i, MeasurableSet (S i))
    (F : ∀ i : Fin r, X i.castSucc → X i.succ → ℝ≥0∞) (C : Fin (r+1) → ℝ≥0∞)
    (hf : ∀ i, Measurable (Function.uncurry (F i)))
    (hb : ∀ i : Fin r, ∀ y ∈ S i.succ, ∫⁻ x in S i.castSucc, F i x y ∂μ i.castSucc ≤ C i.castSucc)
    (hl : μ (Fin.last r) (S (Fin.last r)) ≤ C (Fin.last r)) :
    ∫⁻ x in Set.univ.pi S, ∏ i : Fin r, F i (x i.castSucc) (x i.succ) ∂Measure.pi μ ≤ ∏ i, C i := by
  rw [Measure.restrict_pi_pi]
  apply lintegral_adjacent_prod _ F C hf
  · intro i
    filter_upwards [ae_restrict_mem (hs i.succ)] with y hy using hb i y hy
  · rwa [Measure.restrict_apply_univ]

end
end Matrices
