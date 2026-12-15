module

public import Matrices.PrescribedLabels

@[expose] public section

namespace Matrices.Prescribed
open Finset
noncomputable section
variable {n r : ℕ} (w : Columns n r)

/-- Exponents in the divisor defining a prefix of the active flag. -/
def cut (l : ℕ) (i : Fin r) :=
  (univ.filter (fun t : Fin (countActive w) => t.val < l ∧ primary w t = i)).sup
    (fun t => (depth w t).val + 1)

theorem cut_lt (l : ℕ) (s : Fin (countActive w)) :
    (depth w s).val < cut w l (primary w s) ↔ s.val < l := by
  rw [cut,Finset.lt_sup_iff]
  constructor
  · rintro ⟨t,ht,hd⟩
    obtain ⟨hlt,hi⟩ := (mem_filter.mp ht).2
    have h : s ≤ t := le_of_not_gt fun h => by
      have hh := (active_lt w t s).mp h
      have h' := (hh.resolve_left (by rw [hi];exact lt_irrefl _)).2
      omega
    exact lt_of_le_of_lt h hlt
  intro h
  exact ⟨s,mem_filter.mpr ⟨mem_univ _,h,rfl⟩,Nat.lt_succ_self _⟩

theorem cut_le {F : Factors n r} {A : Mat n} (ha : A.charpoly = F.poly)
    (hw : F.profile A = w) (l : ℕ) : cut w l ≤ F.e := by
  intro i
  refine Finset.sup_le fun s hs => ?_
  rw [← (mem_filter.mp hs).2.2]
  exact F.depth_lt A ha hw s

end
end Matrices.Prescribed
