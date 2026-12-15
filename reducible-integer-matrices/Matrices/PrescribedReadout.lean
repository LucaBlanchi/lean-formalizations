module

public import Matrices.PrescribedLabelSum
public import Matrices.PrescribedStandardBlock

@[expose] public section

namespace Matrices.Prescribed.Factors
open Polynomial Module LinearMap Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {n r : ℕ} (F : Factors n r) (A : Mat n) {w : Columns n r}
    (hw : F.profile A = w)

def chart (s : Fin (countActive w)) := (F.slice_equiv w s A hw).choose

def readout : F.layers A →ₗ[ℚ] (BlockIndex (F.dims w) → ℚ) where
  toFun x l := F.chart A hw l.1 (x (primary w l.1) (depth w l.1)) l.2
  map_add' x y := by funext l;simp
  map_smul' c x := by funext l;simp

include hw in
theorem inactive_eq {i : Fin r} {j : Fin n} (h : w i j = 0)
    (x y : F.Layer A i j) : x = y := by
  have hh : finrank ℚ (F.Layer A i j) = 0 := by
    have hu := primaryColumn_rank A.toLin' (F.monic i) (F.irred i) j.val
    rw [← hu,show primaryColumn A.toLin' (F.p i) j.val = 0 from
      (congrFun (congrFun hw i) j).trans h,mul_zero]
  have := (Module.finrank_eq_zero_iff_of_free ℚ (F.Layer A i j)).mp hh
  exact Subsingleton.elim _ _

theorem readout_injective : Function.Injective (F.readout A hw) := by
  intro x y he
  funext i j
  by_cases h : w i j = 0
  · exact F.inactive_eq A hw h _ _
  obtain ⟨s,rfl,rfl⟩ := active_exists (Nat.pos_of_ne_zero h)
  exact (F.chart A hw s).injective (funext fun l => congrFun he ⟨s,l⟩)

theorem readout_bijective (ha : A.charpoly = F.poly) : Function.Bijective (F.readout A hw) := by
  refine ⟨F.readout_injective A hw, (injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (F.readout_injective A hw)⟩
  rw [(LinearEquiv.ofBijective _ (F.assemble_bijective A ha)).finrank_eq,
    finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_sigma]
  simp [F.dims_sum ha hw]

def adapted (ha : A.charpoly = F.poly) :
    (BlockIndex (F.dims w) → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
  (LinearEquiv.ofBijective _ (F.readout_bijective A hw ha)).symm.trans
    (LinearEquiv.ofBijective _ (F.assemble_bijective A ha))

theorem adapted_readout (ha : A.charpoly = F.poly) (x : F.layers A) :
    F.adapted A hw ha (F.readout A hw x) = F.assemble A x := by
  exact congrArg (F.assemble A)
    ((LinearEquiv.ofBijective _ (F.readout_bijective A hw ha)).symm_apply_apply x)

end
end Matrices.Prescribed.Factors
