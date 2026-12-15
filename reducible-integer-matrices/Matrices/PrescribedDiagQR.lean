module

public import Matrices.PrescribedSplitMeasure
public import Matrices.PrescribedTrigMeasure

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000

variable {r : ℕ} (m : Fin r → ℕ)
abbrev DiagGroup := ∀ i,GL (Fin (m i)) ℝ
def diagHaar := Measure.pi fun i => realGLHaar (Fin (m i))
def diagTrig (g : DiagGroup m) : FlagDiagonal m ℝ := fun i => qrUpper (g i).val
abbrev DiagParam := (∀ i,Fin (m i) → ℝ) × FlagInternal m

def diagDensity (p : DiagParam m) := ∏ i,trigWeight (m i) (p.1 i,p.2 i)
def diagMap (p : DiagParam m) := flagNumericR (m:=m) p.1 p.2

theorem diagTrig_preserving :
    MeasurePreserving (diagTrig m) (diagHaar m) (Measure.pi (fun i => trigHaar (m i))) :=
  measurePreserving_pi (fun i => realGLHaar (Fin (m i))) (fun i => trigHaar (m i)) (f:=fun i g => qrUpper (n:=m i) g.val)
    (fun _ => ⟨measurable_qrUpper.comp real_val_embedding.measurable,rfl⟩)

theorem diagMap_preserving :
    MeasurePreserving (diagMap m) (volume.withDensity (diagDensity m))
      (Measure.pi (fun i => trigHaar (m i))) :=
  split_preserving (μ:=fun i => (volume : Measure (Fin (m i) → ℝ)))
    (ν:=fun i => (volume : Measure (UpperPair (m i) → ℝ))) (f:=fun i => toTrig (m i))
    (w:=fun i => trigWeight (m i)) (fun _ => measurable_trig _)
    (fun _ => measurable_weight _) (fun _ => trig_preserving _)

theorem measurable_diagDensity : Measurable (diagDensity m) :=
  Finset.measurable_prod _ fun i _ => (measurable_weight _).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem diag_haar_qr {f : FlagDiagonal m ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g,f (diagTrig m g) ∂diagHaar m) =
      (∏ i, qrSphereMass (m i)) * ∫⁻ t : ∀ i,Fin (m i) → ℝ,
        ∫⁻ u : FlagInternal m,(∏ i,localDensity (t i)) * f (flagNumericR (m:=m) t u) := by
  let h := (measurable_diagDensity m).mul (hf.comp (diagMap_preserving m).measurable)
  rw [(diagTrig_preserving m).lintegral_comp hf,← (diagMap_preserving m).lintegral_comp hf]
  erw [lintegral_withDensity_eq_lintegral_mul _ (measurable_diagDensity m)
    (hf.comp (diagMap_preserving m).measurable),Measure.volume_eq_prod,lintegral_prod _ h.aemeasurable]
  have hq : (∏ i,qrSphereMass (m i)) ≠ ⊤ := ENNReal.prod_ne_top fun _ _ => qrSphereMass_ne_top _
  rw [← lintegral_const_mul' _ _ hq]
  apply lintegral_congr
  intro t
  rw [← lintegral_const_mul' _ _ hq]
  apply lintegral_congr
  intro u
  simp [diagDensity,trigWeight,diagMap,Finset.prod_mul_distrib,mul_assoc]

end
end Matrices.Prescribed
