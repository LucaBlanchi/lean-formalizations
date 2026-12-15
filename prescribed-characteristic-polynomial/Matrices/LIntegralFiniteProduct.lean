module

public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

namespace Matrices
open MeasureTheory
open scoped ENNReal
noncomputable section

 theorem lintegral_fin_prod {n : ℕ} {E : Fin n → Type*}
    [∀ i, MeasurableSpace (E i)] {μ : ∀ i, Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻ x : E 0 × (∀ i : Fin n, E i.succ), f 0 x.1 * ∏ i, f i.succ (x.2 i)
          ∂(μ 0).prod (Measure.pi (fun i => μ i.succ)) := by
        rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _)]
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
          Fin.prod_univ_succ,Fin.insertNth_zero]
        simp only [Fin.zero_succAbove]
        apply lintegral_congr
        intro x
        rfl
      _ = (∫⁻ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ i.succ := by
        have hm : Measurable (fun x : ∀ i : Fin n, E i.succ => ∏ i, f i.succ (x i)) :=
          Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
        calc
          _ = (∫⁻ x, f 0 x ∂μ 0) *
              (∫⁻ x : ∀ i : Fin n, E i.succ, ∏ i, f i.succ (x i) ∂Measure.pi (fun i => μ i.succ)) :=
            lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable
          _ = _ := by rw [ih (fun i => f i.succ) (fun i => hf i.succ)]
      _ = _ := by rw [Fin.prod_univ_succ]

 theorem lintegral_finite_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] {μ : ∀ i, Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft _ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_prod _ (fun i => hf (e i))

end
end Matrices
