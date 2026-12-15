module

public import Matrices.PrescribedDiagQR

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section

variable {r : ℕ} (m : Fin r → ℕ)

def parJac (R : FlagDiagonal m ℝ) := flagCrossDensity R (fun i => (R i)⁻¹)

theorem measurable_parJac : Measurable (parJac m) := by
  unfold parJac flagCrossDensity
  refine Finset.measurable_prod _ fun p _ => ?_
  simp only [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  apply Measurable.ennreal_ofReal
  exact ((continuous_abs.measurable.comp
    (continuous_id.matrix_det.measurable.comp (measurable_pi_apply p.val.1))).pow_const _).mul
      ((continuous_abs.measurable.comp
        (continuous_id.matrix_det.measurable.comp (measurable_pi_apply p.val.2)).inv).pow_const _)

theorem parJac_ne_top (R : FlagDiagonal m ℝ) : parJac m R ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

def parPoint (R : FlagDiagonal m ℝ) (x : FlagShears m) :=
  blockDiagonal' R * flattenBlock (blockShear (m:=m) (fun p => (x p,0)))

theorem measurable_parPoint : Measurable (Function.uncurry (parPoint m)) := by
  refine Measurable.of_eval_matrix _ fun ⟨i,a⟩ ⟨j,b⟩ => ?_
  simp only [Function.uncurry,parPoint,flattenBlock_left]
  change Measurable fun z : FlagDiagonal m ℝ × FlagShears m =>
    (z.1 i * blockShear (m:=m) (fun p => (z.2 p,0)) i j) a b
  apply Measurable.eval_matrix
  refine measurable_rect_mul ((measurable_pi_apply i).comp measurable_fst) ?_
  unfold blockShear
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_snd
  all_goals exact measurable_const

theorem density_blocks (t : ∀ i,Fin (m i) → ℝ) (u : FlagInternal m) :
    localDensity (flagLogsJoin m t) = (∏ i,localDensity (t i)) * parJac m (flagNumericR (m:=m) t u) := by
  let v := flagLogsJoin m t
  have he : qrFlatDensity v = flagDetDensity (m:=m) t * localDensity v := by
    unfold qrFlatDensity flagDetDensity localDensity
    rw [← exp_sum,show (∑ i,v i) = ∑ i,∑ j,t i j from flag_sum_logs m t,← exp_nat_mul,
      ENNReal.ofReal_mul (exp_pos _).le]
  have h := flag_density_split m t u
  exact (ENNReal.mul_right_inj (show flagDetDensity (m:=m) t ≠ 0 from
    (ENNReal.ofReal_pos.mpr (exp_pos _)).ne') ENNReal.ofReal_ne_top).mp (he.symm.trans h)

end
end Matrices.Prescribed
