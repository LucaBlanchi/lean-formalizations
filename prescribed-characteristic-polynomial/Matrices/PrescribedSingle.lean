module

public import Matrices.PrescribedPrefix

@[expose] public section

namespace Matrices.Prescribed.Factors
open Polynomial Module LinearMap Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {n r : ℕ} (F : Factors n r) (A : Mat n) {w : Columns n r}
    (hw : F.profile A = w) (ha : A.charpoly = F.poly)

private theorem layer_off {p q : Fin r} {i j : Fin n} (x : F.Layer A p i)
    (h : ¬ (p = q ∧ i = j)) :
    (Pi.single p (Pi.single i x) : F.layers A) q j = 0 := by
  by_cases hp : q = p
  · subst q
    rw [Pi.single_eq_same,Pi.single_eq_of_ne (show j ≠ i from fun h' => h ⟨rfl,h'.symm⟩)]
  rw [Pi.single_eq_of_ne hp];rfl

theorem readout_single (s : Fin (countActive w)) (j : Fin (F.dims w s)) :
    F.readout A hw (Pi.single (primary w s) (Pi.single (depth w s)
      ((F.chart A hw s).symm (Pi.single j 1)))) = Pi.single ⟨s,j⟩ 1 := by
  funext l
  obtain ⟨t,i⟩ := l
  by_cases h : s = t
  · subst t
    dsimp only [readout,LinearMap.coe_mk,AddHom.coe_mk]
    rw [Pi.single_eq_same,Pi.single_eq_same,LinearEquiv.apply_symm_apply]
    simp [Pi.single_apply]
  have hl : (⟨t,i⟩ : BlockIndex (F.dims w)) ≠ ⟨s,j⟩ := fun he => h (congrArg Sigma.fst he).symm
  rw [Pi.single_eq_of_ne hl]
  have hz : (Pi.single (primary w s) (Pi.single (depth w s)
       ((F.chart A hw s).symm (Pi.single j 1))) : F.layers A)
       (primary w t) (depth w t) = 0 := by
    apply F.layer_off A
    rintro ⟨hi,hd⟩
    apply h
    apply (activeIso w).injective
    apply Subtype.ext
    apply ofLex.injective
    exact Prod.ext hi hd
  simp only [readout,LinearMap.coe_mk,AddHom.coe_mk,hz,map_zero,Pi.zero_apply]

theorem adapted_single (s : Fin (countActive w)) (j : Fin (F.dims w s)) :
    F.adapted A hw ha (Pi.single ⟨s,j⟩ 1) =
      columnLift (aeval A.toLin' (F.p (primary w s))) (depth w s).val
        ((F.chart A hw s).symm (Pi.single j 1)) := by
  rw [← readout_single F A hw s j,adapted_readout,assemble_single]

end
end Matrices.Prescribed.Factors
