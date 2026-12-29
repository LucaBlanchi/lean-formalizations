module

public import Proofs.Stair

@[expose] public section
open Finset
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {p q n : ℕ}

theorem bd_X (z : Box p (q+1) (n+1)) :
    bd (Grid (p+1) (q+1)) (n+1) (X p q (n+1) z) =
    dX 0 (q+1) (n+1) z - X p q n (bd (Grid p (q+1)) n z) := by
  have h : (bd (Grid (p+1) (q+1)) (n+1)).comp (X p q (n+1)) =
      dX 0 (q+1) (n+1) - (X p q n).comp (bd (Grid p (q+1)) n) := by
    refine lin_ext ?_
    intro f
    rw [LinearMap.comp_apply,X_basis,bd_basis,Fin.sum_univ_succ,LinearMap.sub_apply,
      dX_basis,LinearMap.comp_apply,bd_basis,map_sum]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,
      neg_smul,map_smul,sum_neg_distrib,sub_eq_add_neg]
    congr 1
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [X_basis]
      congr 2
      funext k
      refine Fin.cases ?_ (fun i => ?_) k <;> simp [pathX]
  exact DFunLike.congr_fun h z

theorem dX_X (i : Fin (p+1)) (z : Box p (q+1) n) :
    dX i.succ (q+1) (n+1) (X p q n z) = X (p+1) q n (dX i (q+1) n z) := by
  have h : (dX i.succ (q+1) (n+1)).comp (X p q n) =
      (X (p+1) q n).comp (dX i (q+1) n) := by
    refine lin_ext ?_
    intro f
    rw [LinearMap.comp_apply,LinearMap.comp_apply,X_basis,dX_basis,dX_basis,X_basis]
    congr 1
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [pathX]
  exact DFunLike.congr_fun h z

theorem dY_X (i : Fin (q+1)) (z : Box p (q+1) n) :
    dY i.succ (p+1) (n+1) (X p q n z) = X p (q+1) n (dY i.succ p n z) := by
  have h : (dY i.succ (p+1) (n+1)).comp (X p q n) =
      (X p (q+1) n).comp (dY i.succ p n) := by
    refine lin_ext ?_
    intro f
    rw [LinearMap.comp_apply,LinearMap.comp_apply,X_basis,dY_basis,dY_basis,X_basis]
    congr 1
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [pathX]
  exact DFunLike.congr_fun h z

theorem bd_Y (z : Box (p+1) q (n+1)) :
    bd (Grid (p+1) (q+1)) (n+1) (Y p q (n+1) z) =
    dY 0 (p+1) (n+1) z - Y p q n (bd (Grid (p+1) q) n z) := by
  have h : (bd (Grid (p+1) (q+1)) (n+1)).comp (Y p q (n+1)) =
      dY 0 (p+1) (n+1) - (Y p q n).comp (bd (Grid (p+1) q) n) := by
    refine lin_ext ?_
    intro f
    rw [LinearMap.comp_apply,Y_basis,bd_basis,Fin.sum_univ_succ,LinearMap.sub_apply,
      dY_basis,LinearMap.comp_apply,bd_basis,map_sum]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,
      neg_smul,map_smul,sum_neg_distrib,sub_eq_add_neg]
    congr 1
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Y_basis]
      congr 2
      funext k
      refine Fin.cases ?_ (fun i => ?_) k <;> simp [pathY]
  exact DFunLike.congr_fun h z

theorem dX_Y (i : Fin (p+1)) (z : Box (p+1) q n) :
    dX i.succ (q+1) (n+1) (Y p q n z) = Y (p+1) q n (dX i.succ q n z) := by
  have h : (dX i.succ (q+1) (n+1)).comp (Y p q n) =
      (Y (p+1) q n).comp (dX i.succ q n) := by
    refine lin_ext ?_
    intro f
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Y_basis,dX_basis,dX_basis,Y_basis]
    congr 1
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [pathY]
  exact DFunLike.congr_fun h z

theorem dY_Y (i : Fin (q+1)) (z : Box (p+1) q n) :
    dY i.succ (p+1) (n+1) (Y p q n z) = Y p (q+1) n (dY i (p+1) n z) := by
  have h : (dY i.succ (p+1) (n+1)).comp (Y p q n) =
      (Y p (q+1) n).comp (dY i (p+1) n) := by
    refine lin_ext ?_
    intro f
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Y_basis,dY_basis,dY_basis,Y_basis]
    congr 1
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [pathY]
  exact DFunLike.congr_fun h z

theorem corner (z : Box (p+1) (q+1) n) :
    X (p+1) (q+1) n (dY 0 (p+1) n z) = Y (p+1) (q+1) n (dX 0 (q+1) n z) := by
  have h : (X (p+1) (q+1) n).comp (dY 0 (p+1) n) =
      (Y (p+1) (q+1) n).comp (dX 0 (q+1) n) := by
    refine lin_ext ?_
    intro f
    rw [LinearMap.comp_apply,LinearMap.comp_apply,dY_basis,dX_basis,X_basis,Y_basis]
    congr 1
  exact DFunLike.congr_fun h z

end
end ProductVolume.Singular
