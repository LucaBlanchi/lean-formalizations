module

public import Matrices.FlagCoordinateSplit
public import Matrices.FlagCoordinateUpper
public import Matrices.TwoBlockReductionPullback

@[expose] public section


namespace Matrices
open Matrix MeasureTheory Real
noncomputable section

variable {r n : ℕ}

theorem measurable_unitUpper : Measurable (unitUpper (n := n)) := by
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable fun u => qrEntry (fun _ => 1) u i j
  unfold qrEntry
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const
  · exact measurable_const

theorem logUnitUpper_injective {t s : Fin n → ℝ} {u v : UpperPair n → ℝ}
    (h : diagonal (exp ∘ t) * unitUpper u = diagonal (exp ∘ s) * unitUpper v) :
    t = s ∧ u = v := by
  have he : t = s := by
    funext i
    have hh := Matrix.ext_iff.mpr h i i
    rwa [logUnitUpper_diag, logUnitUpper_diag, exp_eq_exp] at hh
  subst s
  refine ⟨rfl, ?_⟩
  funext p
  have hh := Matrix.ext_iff.mpr h p.val.1 p.val.2
  rw [diagonal_mul, diagonal_mul] at hh
  have hu := mul_left_cancel₀ (exp_ne_zero (t p.val.1)) hh
  simpa only [unitUpper, of_apply, qrEntry, p.property, dite_true] using hu

variable (m : Fin r → ℕ)

theorem flagJoinUpper_injective : Function.Injective (flagJoinUpper m) := by
  rintro ⟨u,x⟩ ⟨v,y⟩ h
  have he (p : FlagUpperIndex m) := congrFun h (flagUpperEquiv m p)
  simp only [flagJoinUpper_apply] at he
  apply Prod.ext
  · funext i a
    exact he (.inl ⟨i,a⟩)
  · funext p
    ext i j
    exact he (.inr ⟨p,i,j⟩)

theorem flagUnitX_injective (u : FlagInternal m) : Function.Injective (flagUnitX m u) := by
  intro x y he
  funext p
  have hd : (unitUpper (u p.val.1)).det = 1 := by
    apply unit_shear_det
    · intro i
      simp [unitUpper,qrEntry]
    · intro i j h
      simp [unitUpper,qrEntry,h.not_gt,h.ne']
  have hu : IsUnit (unitUpper (u p.val.1)).det := hd.symm ▸ isUnit_one
  have hh := congrArg (fun M => (unitUpper (u p.val.1))⁻¹ * M) (congrFun he p)
  simpa only [flagUnitX,nonsing_inv_mul_cancel_left _ _ hu] using hh

abbrev FlagChartParams := (∀ i, Fin (m i) → ℝ) × FlagInternal m × FlagShears m

def flagQRChart (p : FlagChartParams m) :=
  diagonal (exp ∘ flagLogsJoin m p.1) *
    unitUpper (flagJoinUpper m (p.2.1,flagUnitX m p.2.1 p.2.2))

theorem flagQRChart_injective : Function.Injective (flagQRChart m) := by
  rintro ⟨t,u,x⟩ ⟨s,v,y⟩ h
  obtain ⟨he,hf⟩ := logUnitUpper_injective h
  have ht : t = s := by
    funext i j
    simpa only [flagLogsJoin_apply] using congrFun he (orderedBlockIndex m ⟨i,j⟩)
  subst s
  have hp := flagJoinUpper_injective m hf
  have hu : u = v := congrArg Prod.fst hp
  subst v
  have hx : x = y := flagUnitX_injective m u (congrArg Prod.snd hp)
  rw [hx]

theorem measurable_flagQRChart : Measurable (flagQRChart m) := by
  have ht : Measurable (fun p : FlagChartParams m => diagonal (exp ∘ flagLogsJoin m p.1)) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [diagonal_apply,Function.comp_apply,flagLogsJoin,Sigma.uncurry]
    split_ifs
    · fun_prop
    · exact measurable_const
  have hx : Measurable (fun p : FlagChartParams m => flagUnitX m p.2.1 p.2.2) := by
    apply Measurable.of_eval
    intro a
    exact measurable_rect_mul
      (measurable_unitUpper.comp ((measurable_pi_apply a.val.1).comp measurable_snd.fst))
      ((measurable_pi_apply a).comp measurable_snd.snd)
  exact measurable_rect_mul ht (measurable_unitUpper.comp
    ((flagJoinUpper_preserving m).measurable.comp (measurable_snd.fst.prodMk hx)))

def flagReductionDomain (d : Fin r → ℕ) (T B D : ℝ) :=
  flagQRChart (flagSizes d) ''
    (flagLogRegion d T B D ×ˢ flagUnitCube (flagSizes d) ×ˢ flagCube (flagSizes d))

theorem flagReductionDomain_measurable (d : Fin r → ℕ) (T B D : ℝ) :
    MeasurableSet (flagReductionDomain d T B D) := by
  let _ : ∀ a, StandardBorelSpace (UpperEntries (flagSizes d) ℝ a) := fun a =>
    inferInstanceAs (StandardBorelSpace
      (Fin (flagSizes d a.val.1) → Fin (flagSizes d a.val.2) → ℝ))
  let n := ∑ i, flagSizes d i
  let _ : MeasurableSpace.CountablySeparated (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (MeasurableSpace.CountablySeparated (Fin n → Fin n → ℝ))
  exact ((measurable_flagQRChart (flagSizes d)).measurableEmbedding (flagQRChart_injective _)).measurableSet_image'
    ((flagLogRegion_measurable ..).prod ((measurable_flagUnitCube _).prod (flagCube_measurable _)))

theorem flagReductionDomain_iff (d : Fin r → ℕ) (T B D : ℝ)
    (p : FlagChartParams (flagSizes d)) :
    flagQRChart (flagSizes d) p ∈ flagReductionDomain d T B D ↔
      p.1 ∈ flagLogRegion d T B D ∧ p.2.1 ∈ flagUnitCube (flagSizes d) ∧
        p.2.2 ∈ flagCube (flagSizes d) :=
  (flagQRChart_injective _).mem_set_image

end
end Matrices
