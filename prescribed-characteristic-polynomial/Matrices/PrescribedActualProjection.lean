module

public import Matrices.PrescribedConjugatedFlag
public import Matrices.PrescribedPairProjection
public import Matrices.PrescribedStandardZero

@[expose] public section

namespace Matrices.Prescribed.Factors
open Polynomial Module Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {n r : ℕ} (F : Factors n r) (A : Mat n) {w : Columns n r}
    (hw : F.profile A = w) (ha : A.charpoly = F.poly)

theorem conjugated_zero (s : Fin (countActive w)) :
    aeval (unpackBlock (F.conjugated A hw ha) s s) (F.p (primary w s)) = 0 := by
  rw [conjugated_diag,standardBlock_zero]

theorem conjugated_adjacent {s t : Fin (countActive w)} (hst : t.val = s.val+1)
    (hi : primary w s = primary w t) :
    Function.Injective (interProjection (F.irred (primary w s)).separable
      (F.conjugated_zero A hw ha s)
      (show aeval (unpackBlock (F.conjugated A hw ha) t t) (F.p (primary w s)) = 0 from
        by rw [hi]; exact F.conjugated_zero A hw ha t)
      (unpackBlock (F.conjugated A hw ha) s t)).mulVec := by
  refine pair_projection (q:=F.flagPoly (cut w s.val))
    (fun i j h => F.conjugated_triangular A hw ha j i h) hst _ _ _ ?_ ?_
  · intro x hx
    exact (F.conjugated_flag A hw ha s.val x).mpr hx
  intro x hx
  rw [← F.flagPoly_step A hw hst hi] at hx
  exact (F.conjugated_flag A hw ha t.val x).mp hx t le_rfl

end
end Matrices.Prescribed.Factors
