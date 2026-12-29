module

public import Proofs.Steps

@[expose] public section
open Finset
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {p q n : ℕ}

theorem DX_X (z : Box p (q+1) n) :
    DX (p+1) (q+1) (n+1) (X p q n z) =
    dX 0 (q+1) (n+1) (X p q n z) - X (p+1) q n (DX p (q+1) n z) := by
  rw [DX_apply,Fin.sum_univ_succ,DX_apply,map_sum]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_smul,dX_X,map_smul,sum_neg_distrib,sub_eq_add_neg]

theorem DY_Y (z : Box (p+1) q n) :
    DY (p+1) (q+1) (n+1) (Y p q n z) =
    dY 0 (p+1) (n+1) (Y p q n z) - Y p (q+1) n (DY (p+1) q n z) := by
  rw [DY_apply,Fin.sum_univ_succ,DY_apply,map_sum]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_smul,dY_Y,map_smul,sum_neg_distrib,sub_eq_add_neg]

theorem DX_Y (z : Box (p+1) q n) :
    DX (p+1) (q+1) (n+1) (Y p q n z) = dX 0 (q+1) (n+1) (Y p q n z) +
      Y (p+1) q n (DX (p+1) q n z - dX 0 q n z) := by
  rw [DX_apply,Fin.sum_univ_succ,DX_apply]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_smul,add_sub_cancel_left,map_sum,map_smul,dX_Y]

theorem DY_X (z : Box p (q+1) n) :
    DY (p+1) (q+1) (n+1) (X p q n z) = dY 0 (p+1) (n+1) (X p q n z) +
      X p (q+1) n (DY p (q+1) n z - dY 0 p n z) := by
  rw [DY_apply,Fin.sum_univ_succ,DY_apply]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_smul,add_sub_cancel_left,map_sum,map_smul,dY_X]

theorem bd_stair_x (p : ℕ) :
    bd (Grid (p+2) 1) (p+1) (stair (p+2) 1 (p+2)) =
    DX (p+1) 1 (p+1) (stair (p+1) 1 (p+1)) := by
  rw [stair_x,stair_x,bd_basis,DX_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [dX_basis]
  rfl

theorem bd_stair_y (q : ℕ) :
    bd (Grid 1 (q+2)) (q+1) (stair 1 (q+2) (q+2)) =
    DY 1 (q+1) (q+1) (stair 1 (q+1) (q+1)) := by
  rw [stair_y,stair_y,bd_basis,DY_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [dY_basis]
  rfl

theorem bd_stair (p q n : ℕ) (h : n = p + q) (hn : 0 < n) :
    bd (Grid (p+1) (q+1)) n (stair (p+1) (q+1) (n+1)) =
    DX p (q+1) n (stair p (q+1) n) + (-1:ℝ)^p • DY (p+1) q n (stair (p+1) q n) := by
  induction n generalizing p q with
  | zero => omega
  | succ n ih =>
    cases p with
    | zero =>
      have : q = n+1 := by omega
      subst q
      rw [stair.eq_1,map_zero,zero_add,pow_zero,one_smul,bd_stair_y,zero_add]
    | succ p =>
      cases q with
      | zero =>
        have : p = n := by omega
        subst p
        rw [stair.eq_2,map_zero,smul_zero,add_zero,bd_stair_x]
      | succ q =>
        cases n with
        | zero => omega
        | succ k =>
          rw [stair.eq_5 (p+1) (q+1) (k+1),map_add,map_smul,bd_X,bd_Y,
            ih p (q+1) (by omega) (by omega),ih (p+1) q (by omega) (by omega),
            stair.eq_5 p (q+1) k,stair.eq_5 (p+1) q k]
          simp only [map_add,map_smul,DX_X,DX_Y,DY_X,DY_Y,map_neg,map_sub,corner,
            pow_succ,mul_neg_one,neg_smul,smul_sub,smul_add,smul_neg]
          abel

end
end ProductVolume.Singular
