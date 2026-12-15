module

public import Matrices.FlagOrderIndex
public import Matrices.UpperCoordinateSplit
public import Matrices.FlagCube

@[expose] public section


namespace Matrices
open MeasureTheory Set Matrix
open scoped ENNReal
noncomputable section

theorem sigmaUncurry_preserving {ι : Type*} [Fintype ι] (κ : ι → Type*) [∀ i, Fintype (κ i)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun i (_ : κ i) => ℝ)).symm := by
  let e := (MeasurableEquiv.piCurry (fun i (_ : κ i) => ℝ)).symm
  refine ⟨e.measurable, Eq.symm ?_⟩
  rw [volume_pi]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have he : e ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi (fun j => s ⟨i,j⟩)) := by
    ext x
    simp [Set.mem_pi,e,Sigma.forall,Sigma.uncurry]
  rw [he,volume_pi_pi,Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun _ _ => volume_pi_pi _

variable {r : ℕ} (m : Fin r → ℕ)

def flagLogsJoin (t : ∀ i, Fin (m i) → ℝ) (j : Fin (∑ i, m i)) :=
  Sigma.uncurry t ((orderedBlockIndex m).symm j)

@[simp] theorem flagLogsJoin_apply (t : ∀ i, Fin (m i) → ℝ) (i : Fin r) (j : Fin (m i)) :
    flagLogsJoin m t (orderedBlockIndex m ⟨i,j⟩) = t i j := by
  rw [flagLogsJoin, Equiv.symm_apply_apply]
  rfl

theorem lintegral_flagLogsJoin (F : (Fin (∑ i, m i) → ℝ) → ℝ≥0∞) :
    (∫⁻ t, F (flagLogsJoin m t)) = ∫⁻ v, F v := by
  let e := (MeasurableEquiv.piCurry (fun i (_ : Fin (m i)) => ℝ)).symm
  let d := MeasurableEquiv.arrowCongr' (orderedBlockIndex m) (MeasurableEquiv.refl ℝ)
  have he : MeasurePreserving e := sigmaUncurry_preserving _
  have hd : MeasurePreserving d :=
    volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume)
  exact (hd.comp he).lintegral_comp_emb (e.trans d).measurableEmbedding F

abbrev FlagInternal := ∀ i, UpperPair (m i) → ℝ
abbrev FlagShears := ∀ a, UpperEntries m ℝ a

def flagJoinUpper (z : FlagInternal m × FlagShears m) (p : UpperPair (∑ i, m i)) :=
  Sum.elim (Sigma.uncurry z.1) (Sigma.uncurry fun a => uncurryMatrix (z.2 a))
    ((flagUpperEquiv m).symm p)

theorem flagJoinUpper_apply (u : FlagInternal m) (X : FlagShears m) (p : FlagUpperIndex m) :
    flagJoinUpper m (u,X) (flagUpperEquiv m p) =
      Sum.elim (Sigma.uncurry u) (Sigma.uncurry fun a => uncurryMatrix (X a)) p := by
  simp [flagJoinUpper]

local instance sigmaUpperEntries (a : UpperPair r) :
    SigmaFinite (volume : Measure (UpperEntries m ℝ a)) :=
  inferInstanceAs (SigmaFinite (volume : Measure (Fin (m a.val.1) → Fin (m a.val.2) → ℝ)))

theorem flagJoinUpper_preserving : MeasurePreserving (flagJoinUpper m) := by
  have hp := volume_preserving_pi (α' := UpperEntries m ℝ)
    (β' := fun a => Fin (m a.val.1) × Fin (m a.val.2) → ℝ)
    (fun _ => uncurryMatrix_preserving _ _)
  have hx := (sigmaUncurry_preserving (fun a : UpperPair r =>
    Fin (m a.val.1) × Fin (m a.val.2))).comp hp
  have hu := sigmaUncurry_preserving (fun i => UpperPair (m i))
  have hs := (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : FlagUpperIndex m => ℝ)).comp
    (hu.prod hx)
  exact (volume_preserving_arrowCongr' (flagUpperEquiv m) (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)).comp hs

def flagUnitX (u : FlagInternal m) (X : FlagShears m) : FlagShears m :=
  fun a => unitUpper (u a.val.1) * X a

theorem flagUnitX_preserving (u : FlagInternal m) : MeasurePreserving (flagUnitX m u) := by
  refine volume_preserving_pi (α' := UpperEntries m ℝ) (β' := UpperEntries m ℝ)
    (f := fun a X => unitUpper (u a.val.1) * X) fun a => ?_
  apply unit_shear_preserving
  · intro i
    simp [unitUpper,qrEntry]
  · intro i j h
    simp [unitUpper,qrEntry,not_lt.mpr h.le,h.ne']

theorem lintegral_flag_upper_shear {F : (UpperPair (∑ i, m i) → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ p, F p) = ∫⁻ u, ∫⁻ X, F (flagJoinUpper m (u, flagUnitX m u X)) := by
  have hp := flagJoinUpper_preserving m
  have hm := hF.comp hp.measurable
  rw [← hp.lintegral_comp hF, Measure.volume_eq_prod,
    lintegral_prod (fun z => F (flagJoinUpper m z)) hm.aemeasurable]
  apply lintegral_congr
  intro u
  exact ((flagUnitX_preserving m u).lintegral_comp (hm.comp measurable_prodMk_left)).symm

end
end Matrices
