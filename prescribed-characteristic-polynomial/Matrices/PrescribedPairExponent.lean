module

public import Matrices.PrescribedActiveExponent
public import Matrices.SeparationOrder

@[expose] public section
namespace Matrices
open Finset
noncomputable section

theorem crossDegree_upperPair {r : ℕ} (m : Fin r → ℕ) :
    crossDegree m = ∑ p : UpperPair r,m p.val.1*m p.val.2 := by
  symm
  calc
    _ = ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1<p.2),m p.1*m p.2 := by
      rw [←Finset.sum_subtype_eq_sum_filter]
      exact Finset.sum_congr (by ext;simp) fun _ _ => rfl
    _ = _ := by
      rw [Finset.sum_filter,Fintype.sum_prod_type]
      rfl
namespace Prescribed
variable {n r : ℕ} (F : Factors n r) {A : Mat n} {w : Columns n r}
theorem Factors.active_pair_exponent (ha : A.charpoly=F.poly) (hw : F.profile A=w) :
    exponent F w = (∑ p : UpperPair (countActive w),F.dims w p.val.1*F.dims w p.val.2) +
      ∑ s,(length w s)^2 * (F.p (primary w s)).natDegree.choose 2 := by
  rw [F.active_exponent ha hw,crossDegree_upperPair]
  rfl
end Prescribed
end
end Matrices
