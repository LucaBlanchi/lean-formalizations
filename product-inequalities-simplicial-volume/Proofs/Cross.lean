module

public import Proofs.Leibniz

@[expose] public section
open Finset
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {K L : Family} {p q n : ℕ}

def gridMap (K L : Family) (x : K.obj p) (y : L.obj q) (n : ℕ) :
    Box p q n →ₗ[ℝ] C (product K L) n :=
  Chain.bind (fun f =>
    basis (K.res x (Prod.fst ∘ (f : Path p q n)), L.res y (Prod.snd ∘ f)))

theorem gridMap_basis (x : K.obj p) (y : L.obj q) (f : Path p q n) :
    gridMap K L x y n (basis f) =
    basis (K.res x (Prod.fst ∘ f), L.res y (Prod.snd ∘ f)) := bind_basis _ _

/-- Bilinear extension of an arbitrary staircase chain on the grid. -/
def fromGrid (K L : Family) (z : Box p q n) :
    C K p →ₗ[ℝ] C L q →ₗ[ℝ] C (product K L) n :=
  Finsupp.linearCombination ℝ (fun x : K.obj p =>
    Chain.bind (fun y : L.obj q => gridMap K L x y n z))

theorem fromGrid_basis (z : Box p q n) (x : K.obj p) (y : L.obj q) :
    fromGrid K L z (basis x) (basis y) = gridMap K L x y n z := by
  unfold fromGrid
  unfold basis
  rw [Finsupp.linearCombination_single,one_smul]
  exact bind_basis _ _

/-- The real signed shuffle product on chains. -/
def cross (K L : Family) (p q : ℕ) :=
  fromGrid K L (stair (p+1) (q+1) (p+q+1))

theorem grid_bd (x : K.obj p) (y : L.obj q) (z : Box p q (n+1)) :
    bd (product K L) n (gridMap K L x y (n+1) z) = gridMap K L x y n (bd (Grid p q) n z) := by
  have h : (bd (product K L) n).comp (gridMap K L x y (n+1)) =
      (gridMap K L x y n).comp (bd (Grid p q) n) := by
    refine lin_ext ?_
    intro f
    rw [LinearMap.comp_apply,LinearMap.comp_apply,gridMap_basis,bd_basis,bd_basis,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,gridMap_basis]
    simp only [K.compose,L.compose]
    rfl
  exact DFunLike.congr_fun h z

theorem grid_dX (x : K.obj (p+1)) (y : L.obj q) (i : Fin (p+1)) (z : Box p q n) :
    gridMap K L x y n (dX i q n z) = gridMap K L (K.res x i.succAbove) y n z := by
  have h : (gridMap K L x y n).comp (dX i q n) = gridMap K L (K.res x i.succAbove) y n := by
    refine lin_ext ?_
    intro f
    rw [LinearMap.comp_apply,dX_basis,gridMap_basis,gridMap_basis,K.compose]
    rfl
  exact DFunLike.congr_fun h z

theorem grid_dY (x : K.obj p) (y : L.obj (q+1)) (j : Fin (q+1)) (z : Box p q n) :
    gridMap K L x y n (dY j p n z) = gridMap K L x (L.res y j.succAbove) n z := by
  have h : (gridMap K L x y n).comp (dY j p n) = gridMap K L x (L.res y j.succAbove) n := by
    refine lin_ext ?_
    intro f
    rw [LinearMap.comp_apply,dY_basis,gridMap_basis,gridMap_basis,L.compose]
    rfl
  exact DFunLike.congr_fun h z

theorem bd_cross (h : 0 < p + q) (x : C K (p+1)) (y : C L (q+1)) :
    bd (product K L) (p+q) (cross K L p q x y) =
      fromGrid K L (stair p (q+1) (p+q)) (bd K p x) y +
      (-1:ℝ)^p • fromGrid K L (stair (p+1) q (p+q)) x (bd L q y) := by
  induction x using Chain.linear_induction with
  | hz => simp
  | hs x x' h h' => simp only [map_add,LinearMap.add_apply,h,h',smul_add]; abel
  | hm c x h => simp only [map_smul, LinearMap.smul_apply,h,smul_add]; rw [smul_comm c ((-1:ℝ)^p)]
  | hb a =>
    induction y using Chain.linear_induction with
    | hz => simp
    | hs y y' h h' => simp only [map_add,h,h',smul_add]; abel
    | hm c y h => simp only [map_smul,h,smul_add]; rw [smul_comm c ((-1:ℝ)^p)]
    | hb b =>
      rw [cross,fromGrid_basis,grid_bd,bd_stair p q _ rfl h,
          DX_apply,DY_apply,bd_basis,bd_basis]
      simp only [map_add,map_smul,map_sum,grid_dX,grid_dY,LinearMap.sum_apply,
        LinearMap.smul_apply,fromGrid_basis]

end
end ProductVolume.Singular
