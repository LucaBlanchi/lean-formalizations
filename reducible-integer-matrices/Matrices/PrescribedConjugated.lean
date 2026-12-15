module

public import Matrices.PrescribedSingle

@[expose] public section

namespace Matrices.Prescribed.Factors
open Polynomial Module LinearMap Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {n r : ℕ} (F : Factors n r) (A : Mat n) {w : Columns n r}
    (hw : F.profile A = w) (ha : A.charpoly = F.poly)

private theorem slice_off {p q : Fin r} {i j : Fin n} (x : F.Layer A p i)
    (h : ¬ (p = q ∧ i = j)) :
    (Pi.single p (Pi.single i x) : F.layers A) q j = 0 := by
  by_cases hp : q = p
  · subst q
    rw [Pi.single_eq_same,Pi.single_eq_of_ne (show j ≠ i from fun h' => h ⟨rfl,h'.symm⟩)]
  rw [Pi.single_eq_of_ne hp];rfl

def conjugated := LinearMap.toMatrix'
  ((F.adapted A hw ha).symm.toLinearMap ∘ₗ A.toLin' ∘ₗ (F.adapted A hw ha).toLinearMap)

theorem conjugated_apply (x : BlockIndex (F.dims w) → ℚ) :
    F.adapted A hw ha (F.conjugated A hw ha *ᵥ x) = A *ᵥ F.adapted A hw ha x := by
  rw [conjugated,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

theorem conjugated_column (s : Fin (countActive w)) (j : Fin (F.dims w s)) :
    let i := primary w s
    let d := depth w s
    let x := (F.chart A hw s).symm (Pi.single j 1)
    let y := A.toLin'.restrict (columnLayer_invariant A.toLin' (F.p i) d.val) x
    ∀ t : Fin (countActive w), s ≤ t → ∀ l,
      F.conjugated A hw ha ⟨t,l⟩ ⟨s,j⟩ =
        F.readout A hw (Pi.single i (Pi.single d y)) ⟨t,l⟩ := by
  intro i d x y
  let z := F.conjugated A hw ha *ᵥ Pi.single ⟨s,j⟩ 1 - F.readout A hw (Pi.single i (Pi.single d y))
  have hz : F.adapted A hw ha z ∈ F.flag A (cut w s.val) := by
    unfold z
    rw [map_sub,conjugated_apply,adapted_single,adapted_readout,assemble_single,flag_eq]
    apply Submodule.mem_iSup_of_mem (primary w s)
    rw [cut_depth F A hw s]
    exact columnLift_triangular A.toLin' (F.p i) d.val x
  intro t ht l
  have he := (F.adapted_flag A hw ha _ z).mp hz t ht l
  unfold z at he
  rw [Matrix.mulVec_single_one,Pi.sub_apply] at he
  exact sub_eq_zero.mp he

theorem conjugated_triangular (s t : Fin (countActive w)) (h : s < t) :
    unpackBlock (F.conjugated A hw ha) t s = 0 := by
  ext i j
  change F.conjugated A hw ha ⟨t,i⟩ ⟨s,j⟩ = 0
  rw [F.conjugated_column A hw ha s j t h.le i]
  dsimp only [readout,LinearMap.coe_mk,AddHom.coe_mk]
  by_cases hi : primary w t = primary w s
  · have hd : depth w t ≠ depth w s := by
      have hh := (active_lt w s t).mp h
      exact (hh.resolve_left (by rw [hi];exact lt_irrefl _)).2.ne'
    rw [F.slice_off A _ (fun h => hd h.2.symm),map_zero];rfl
  rw [Pi.single_eq_of_ne hi]
  simp

theorem conjugated_diag (s : Fin (countActive w)) :
    unpackBlock (F.conjugated A hw ha) s s = F.standardBlock w s := by
  ext i j
  change F.conjugated A hw ha ⟨s,i⟩ ⟨s,j⟩ = _
  rw [F.conjugated_column A hw ha s j s le_rfl i]
  dsimp only [readout,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Pi.single_eq_same,Pi.single_eq_same]
  have he := (F.slice_equiv w s A hw).choose_spec
  unfold chart
  rw [he,LinearEquiv.apply_symm_apply,Matrix.mulVec_single_one]
  rfl

end
end Matrices.Prescribed.Factors
