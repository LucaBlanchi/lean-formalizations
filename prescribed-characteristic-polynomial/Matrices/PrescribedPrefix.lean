module

public import Matrices.PrescribedReadout
public import Matrices.PrescribedCut

@[expose] public section

namespace Matrices.Prescribed.Factors
open Polynomial Module LinearMap Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {n r : ℕ} (F : Factors n r) (A : Mat n) {w : Columns n r}
    (hw : F.profile A = w) (ha : A.charpoly = F.poly)

theorem adapted_flag (l : ℕ) (x : BlockIndex (F.dims w) → ℚ) :
    F.adapted A hw ha x ∈ F.flag A (cut w l) ↔
      ∀ s : Fin (countActive w),l ≤ s.val → ∀ i,x ⟨s,i⟩ = 0 := by
  obtain ⟨y,rfl⟩ := (F.readout_bijective A hw ha).2 x
  rw [adapted_readout,flag_support_iff _ _ ha _ (fun i =>
    (cut_le w ha hw l i).trans (F.size_bounds.2 i))]
  constructor
  · intro h s hs i
    have hh := h (primary w s) (depth w s) (not_lt.mp fun he => (not_lt.mpr hs)
      ((cut_lt w l s).mp he))
    change F.chart A hw s (y (primary w s) (depth w s)) i = 0
    rw [hh,map_zero];rfl
  intro h i j hj
  by_cases hz : w i j = 0
  · exact F.inactive_eq A hw hz _ _
  obtain ⟨s,rfl,rfl⟩ := active_exists (Nat.pos_of_ne_zero hz)
  have he := h s (not_lt.mp fun he => (not_lt.mpr hj) ((cut_lt w l s).mpr he))
  apply (F.chart A hw s).injective
  rw [map_zero]
  exact funext he

include hw in
theorem cut_depth (s : Fin (countActive w)) :
    cut w s.val (primary w s) = (depth w s).val := by
  apply le_antisymm (not_lt.mp (fun h => (lt_irrefl _) ((cut_lt w _ s).mp h)))
  by_contra! h
  let j : Fin n := ⟨cut w s.val (primary w s),h.trans (depth w s).isLt⟩
  have hu : ∀ i j k,j ≤ k → w i k ≤ w i j := by
    rw [← hw]; exact fun i j k h => primaryColumn_antitone _ _ h
  have hj : j < depth w s := h
  obtain ⟨t,ht,ht'⟩ := active_exists ((length_pos w s).trans_le (hu _ _ _ hj.le))
  have hs : t < s := (active_lt w t s).mpr (.inr ⟨ht,by rwa [ht']⟩)
  have he := (cut_lt w s.val t).mpr hs
  rw [ht,ht'] at he
  exact lt_irrefl _ he

end
end Matrices.Prescribed.Factors
