module

public import Proofs.Growth
public import Proofs.Cross

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {K L : Family} {k p q n : ℕ}

def sample (h : Co (product K L) n) (x : C K p) (y : C L q) (u : Path p q n) :=
  h (fromGrid K L (basis u) x y)

theorem sample_lin (h : Co (product K L) n) (x : C K p) (y : C L q) (z : Box p q n) :
    lin (sample h x y) z = h (fromGrid K L z x y) := by
  induction z using Chain.linear_induction with
  | hz =>
    have e : fromGrid K L (0 : Box p q n) = 0 := by
      refine lin_ext fun a => lin_ext fun b => ?_
      rw [fromGrid_basis,map_zero];rfl
    simp [e]
  | hs u v h1 h2 =>
    have e : fromGrid K L (u + v) = fromGrid K L u + fromGrid K L v := by
      refine lin_ext fun a => lin_ext fun b => ?_
      rw [LinearMap.add_apply,LinearMap.add_apply,fromGrid_basis,fromGrid_basis,
        fromGrid_basis,map_add]
    rw [map_add,e,LinearMap.add_apply,LinearMap.add_apply,map_add,h1,h2]
  | hm c u h1 =>
    have e : fromGrid K L (c • u) = c • fromGrid K L u := by
      refine lin_ext fun a => lin_ext fun b => ?_
      rw [LinearMap.smul_apply,LinearMap.smul_apply,fromGrid_basis,fromGrid_basis,map_smul]
    rw [map_smul,e,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,h1]
  | hb a => rw [lin_basis];rfl

theorem sample_bound (h : Co (product K L) n) (hb : BoundedBy h 1)
    (x : C K p) (y : C L q) (u : Path p q n) : |sample h x y u| ≤ ‖x‖ * ‖y‖ := by
  have B (a : K.obj p) :
      ‖(h.comp ((fromGrid K L (basis u)) (basis a))) y‖ ≤ ‖y‖ := by
    refine le_trans (Chain.bound (K := 1) ?_ y) (one_mul _).le
    intro b
    rw [LinearMap.comp_apply,fromGrid_basis,gridMap_basis,Real.norm_eq_abs]
    exact hb _
  rw [mul_comm]
  have E := Chain.bound (f := h.comp ((fromGrid K L (basis u)).flip y)) B x
  rw [Real.norm_eq_abs] at E
  exact E

theorem sample_rows (h : Co (product K L) n) (x : C K p) (y : C L q)
    (r : Fin k → Fin p) (u : Path k q n) :
    sample h x y (reindexRows r u) = sample h (rest K r x) y u := by
  unfold sample
  induction x using Chain.linear_induction with
  | hz => simp
  | hs x x' h1 h2 => simp only [map_add,LinearMap.add_apply,h1,h2]
  | hm c x h1 => simp only [map_smul,LinearMap.smul_apply,h1]
  | hb a =>
    induction y using Chain.linear_induction with
    | hz => simp
    | hs y y' h1 h2 => simp only [map_add,h1,h2]
    | hm c y h1 => simp only [map_smul,h1]
    | hb b =>
      rw [rest_basis,fromGrid_basis,fromGrid_basis,gridMap_basis,gridMap_basis,K.compose]
      rfl

theorem sample_cols (h : Co (product K L) n) (x : C K p) (y : C L q)
    (r : Fin k → Fin q) (u : Path p k n) :
    sample h x y (reindexCols r u) = sample h x (rest L r y) u := by
  unfold sample
  induction x using Chain.linear_induction with
  | hz => simp
  | hs x x' h1 h2 => simp only [map_add,LinearMap.add_apply,h1,h2]
  | hm c x h1 => simp only [map_smul,LinearMap.smul_apply,h1]
  | hb a =>
    induction y using Chain.linear_induction with
    | hz => simp
    | hs y y' h1 h2 => simp only [map_add,h1,h2]
    | hm c y h1 => simp only [map_smul,h1]
    | hb b =>
      rw [rest_basis,fromGrid_basis,fromGrid_basis,gridMap_basis,gridMap_basis,L.compose]
      rfl

theorem sample_omit (h : Co (product K L) n) (x : C K p) (y : C L q) (u : Path p q n)
    (hy : rest L (Prod.snd ∘ u) y = 0) : sample h x y u = 0 := by
  have E : fromGrid K L (basis u) x y =
      fromGrid K L (basis (fun i => ((u i).1,i) : Path p n n)) x (rest L (Prod.snd ∘ u) y) := by
    clear hy
    induction x using Chain.linear_induction with
    | hz => simp
    | hs x x' h1 h2 => simp only [map_add,LinearMap.add_apply,h1,h2]
    | hm c x h1 => simp only [map_smul,LinearMap.smul_apply,h1]
    | hb a =>
      induction y using Chain.linear_induction with
      | hz => simp
      | hs y y' h1 h2 => simp only [map_add,h1,h2]
      | hm c y h1 => simp only [map_smul,h1]
      | hb b =>
        rw [rest_basis,fromGrid_basis,fromGrid_basis,gridMap_basis,gridMap_basis,L.compose]
        rfl
  rw [sample,E,hy,map_zero,map_zero]

theorem sample_swap (h : Co (product K L) n) (x : C K p) (y : C L q)
    (i j : Fin n) (ne : i ≠ j) (u : Path p q n) :
    sample (alternating h) x y (u ∘ swap i j) = -sample (alternating h) x y u := by
  unfold sample
  induction x using Chain.linear_induction with
  | hz => simp
  | hs x x' h1 h2 => simp only [map_add,LinearMap.add_apply,h1,h2,neg_add]
  | hm c x h1 => simp only [map_smul,LinearMap.smul_apply,h1,smul_neg]
  | hb a =>
    induction y using Chain.linear_induction with
    | hz => simp
    | hs y y' h1 h2 => simp only [map_add,h1,h2,neg_add]
    | hm c y h1 => simp only [map_smul,h1,smul_neg]
    | hb b =>
      rw [fromGrid_basis,fromGrid_basis,gridMap_basis,gridMap_basis,alternating,
        LinearMap.comp_apply,LinearMap.comp_apply,←map_neg,←alt_swap _ i j ne]
      simp only [product,K.compose,L.compose]
      rfl

theorem sample_closed (h : Co (product K L) n) (hc : Closed h)
    (x : C K p) (y : C L q) (u : Path p q (n+1)) :
    (∑ i : Fin (n+1), (-1:ℝ)^i.val * sample h x y (u ∘ i.succAbove)) = 0 := by
  have e := sample_lin h x y (bd (Grid p q) n (basis u))
  have hd : fromGrid K L (bd (Grid p q) n (basis u)) x y =
      bd (product K L) n (fromGrid K L (basis u) x y) := by
    clear e
    induction x using Chain.linear_induction with
    | hz => simp
    | hs x x' h1 h2 => simp only [map_add,LinearMap.add_apply,h1,h2]
    | hm c x h1 => simp only [map_smul,LinearMap.smul_apply,h1]
    | hb a =>
      induction y using Chain.linear_induction with
      | hz => simp
      | hs y y' h1 h2 => simp only [map_add,h1,h2]
      | hm c y h1 => simp only [map_smul,h1]
      | hb b => rw [fromGrid_basis,fromGrid_basis,grid_bd]
  rw [hd,hc,bd_basis,map_sum] at e
  simp only [map_smul,smul_eq_mul] at e
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
  rw [lin_basis]

end
end ProductVolume.Singular
