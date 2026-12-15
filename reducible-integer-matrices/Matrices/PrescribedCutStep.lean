module

public import Matrices.PrescribedPrefix

@[expose] public section

namespace Matrices.Prescribed.Factors
open Polynomial Module LinearMap Matrix Finset
noncomputable section
variable {n r : ℕ} (F : Factors n r) (A : Mat n) {w : Columns n r}
    (hw : F.profile A = w) {s t : Fin (countActive w)}

theorem cut_other (hst : t.val = s.val+1) (i : Fin r) (hi : i ≠ primary w s) :
    cut w t.val i = cut w s.val i := by
  have he : (univ.filter (fun u : Fin (countActive w) => u.val < t.val ∧ primary w u = i)) =
      (univ.filter (fun u : Fin (countActive w) => u.val < s.val ∧ primary w u = i)) := by
    ext u
    simp only [mem_filter,mem_univ,true_and]
    by_cases h : primary w u = i
    · have hne : u ≠ s := fun he => hi (h.symm.trans (congrArg (primary w) he))
      simp only [h,and_true];omega
    simp [h]
  unfold cut
  rw [he]

include hw in
theorem flagPoly_step (hst : t.val = s.val+1) (hi : primary w s = primary w t) :
    F.flagPoly (cut w t.val) = F.p (primary w s) * F.flagPoly (cut w s.val) := by
  unfold flagPoly
  rw [← mul_prod_erase _ (fun i => F.p i ^ cut w t.val i) (mem_univ (primary w s)),
    ← mul_prod_erase _ (fun i => F.p i ^ cut w s.val i) (mem_univ (primary w s)),← mul_assoc]
  congr 1
  · rw [show cut w t.val (primary w s) = (depth w t).val from
      hi.symm ▸ F.cut_depth A hw t,F.cut_depth A hw s,F.successive_depth A hw hst hi,pow_succ']
  apply Finset.prod_congr rfl
  intro i h
  rw [cut_other hst i (mem_erase.mp h).1]

end
end Matrices.Prescribed.Factors
