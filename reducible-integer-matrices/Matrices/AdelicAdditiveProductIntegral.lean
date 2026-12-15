module

public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

namespace Matrices
open MeasureTheory Fintype
open scoped ENNReal
noncomputable section

theorem additive_lintegral_fin {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g (x : ∀ i : Fin n, E i.succ) := ∏ i : Fin n, f i.succ (x i)
    have hg : Measurable g := Finset.measurable_prod _ fun i _ =>
      (hf i.succ).comp (measurable_pi_apply i)
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,
      Fin.zero_succAbove,Fin.cons_zero]
    exact (lintegral_prod_mul (μ:=μ 0) (ν:=Measure.pi (fun i : Fin n => μ i.succ))
      (hf 0).aemeasurable hg.aemeasurable).trans
      (congrArg (_ * ·) (ih (μ:=fun i => μ i.succ) _ (fun i => hf i.succ)))

theorem additive_lintegral_pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : ι) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂μ i := by
  let e := (equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft _ e).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  exact additive_lintegral_fin _ (fun i => hf (e i))

end
end Matrices
