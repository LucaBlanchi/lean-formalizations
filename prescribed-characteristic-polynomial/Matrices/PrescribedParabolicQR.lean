module

public import Matrices.PrescribedParCoordinates

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {r : ℕ} (m : Fin r → ℕ)

def qrAmbient (g : GL (Fin (∑ i,m i)) ℝ) :=
  (qrUpper g.val).submatrix (orderedBlockIndex m) (orderedBlockIndex m)

def blockSphere := ∏ i, qrSphereMass (m i)

theorem blockSphere_pos : 0 < blockSphere m :=
  pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => (qrSphereMass_pos _).ne')

theorem blockSphere_ne_top : blockSphere m ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => qrSphereMass_ne_top _

theorem haar_parabolic {f : Matrix (BlockIndex m) (BlockIndex m) ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    blockSphere m * (∫⁻ g,f (qrAmbient m g) ∂realGLHaar (Fin (∑ i,m i))) =
      qrSphereMass (∑ i,m i) * ∫⁻ g,parJac m (diagTrig m g) *
        ∫⁻ X,f (parPoint m (diagTrig m g) X) ∂volume ∂diagHaar m := by
  let e := orderedBlockIndex m
  let F := fun A : Matrix (Fin (∑ i,m i)) (Fin (∑ i,m i)) ℝ => f (A.submatrix e e)
  have hF : Measurable F := hf.comp (.of_eval_matrix _ fun _ _ => Matrix.measurable_apply)
  let J := fun R : FlagDiagonal m ℝ => parJac m R * ∫⁻ X,f (parPoint m R X)
  let _ : ∀ a, SigmaFinite (volume : Measure (UpperEntries m ℝ a)) := fun a =>
    inferInstanceAs (SigmaFinite (volume : Measure (Fin (m a.val.1) → Fin (m a.val.2) → ℝ)))
  have hJ : Measurable J := (measurable_parJac m).mul
    (hf.comp (measurable_parPoint m)).lintegral_prod_right'
  change blockSphere m * (∫⁻ g,F (qrUpper g.val) ∂realGLHaar (Fin (∑ i,m i))) =
    qrSphereMass (∑ i,m i) * ∫⁻ g,J (diagTrig m g) ∂diagHaar m
  rw [haar_qr hF,diag_haar_qr m hJ,mul_left_comm]
  congr 2
  rw [← lintegral_flagLogsJoin m]
  apply lintegral_congr
  intro t
  have hu : Measurable (fun u => F (diagonal (exp ∘ flagLogsJoin m t) * unitUpper u)) := hF.comp (measurable_rect_mul
    (measurable_const (a:=diagonal (exp ∘ flagLogsJoin m t))) measurable_unitUpper)
  rw [lintegral_flag_upper_shear m hu,
    ← lintegral_const_mul' (localDensity (flagLogsJoin m t)) _
      (show localDensity (flagLogsJoin m t) ≠ ⊤ from ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro u
  change localDensity (flagLogsJoin m t) * (∫⁻ X,F (flagQRChart m (t,u,X))) =
    (∏ i,localDensity (t i)) * J (flagNumericR (m:=m) t u)
  rw [density_blocks m t u,mul_assoc]
  unfold J
  congr 2
  apply lintegral_congr
  intro X
  exact congrArg f (flagQRChart_blocks t u X (fun _ => 0))

end
end Matrices.Prescribed
