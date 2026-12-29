module

public import Proofs.Choice

@[expose] public section
open Finset
namespace ProductVolume.Singular.Rectangle
noncomputable section
open Chain

variable {a b p q n : ℕ}

def join (z : V a b) (n : ℕ) : Box a b n →ₗ[ℝ] Box a b (n+1) :=
  Chain.bind (fun u => basis (Fin.cons z (u : Path a b n) : Path a b (n+1)))

theorem join_basis (z : V a b) (u : Path a b n) :
    join z n (basis u) = basis (Fin.cons z u : Path a b (n+1)) := bind_basis _ _

theorem join_bd (z : V a b) (u : Box a b (n+1)) :
    bd (Grid a b) (n+1) (join z (n+1) u) = u - join z n (bd (Grid a b) n u) := by
  induction u using Chain.linear_induction with
  | hz => simp
  | hs x y hx hy => simp only [map_add,hx,hy]; abel
  | hm c x hx => simp only [map_smul,hx,smul_sub]
  | hb u =>
    rw [join_basis,bd_basis,Fin.sum_univ_succ,bd_basis,map_sum]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,
      sum_neg_distrib,map_smul,sub_eq_add_neg]
    have h : (Fin.cons z u : Path a b (n+2)) ∘ (0 : Fin (n+2)).succAbove = u := by
      funext i; simp
    change basis ((Fin.cons z u : Path a b (n+2)) ∘ (0 : Fin (n+2)).succAbove) + _ = _
    rw [h]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [join_basis]
    have e : (Fin.cons z u : Path a b (n+2)) ∘ i.succ.succAbove =
        (Fin.cons z (u ∘ i.succAbove) : Path a b (n+1)) := by
      funext j
      cases j using Fin.cases <;> simp
    exact congrArg (fun v => (-1:ℝ)^i.val • basis v) e

def initial (a b : ℕ) : Field a b (Box a b 0) :=
  fun p _ _ _ => if p = 0 then basis (Fin.elim0 : Path a b 0) else 0

def tile (w : Pick a b) : (n : ℕ) → Field a b (Box a b n)
  | 0 => initial a b
  | n+1 => fun p q x y => if p = 0 ∨ q = 0 then 0 else
      join (w.get (region x y)) n (diff (tile w n) p q x y)

theorem tile_step (w : Pick a b) (n : ℕ) (x : Fin (p+1) → Fin a) (y : Fin (q+1) → Fin b) :
    tile w (n+1) (p+1) (q+1) x y =
      join (w.get (region x y)) n (diff (tile w n) (p+1) (q+1) x y) := by simp [tile]

theorem tile_start (w : Pick a b) (x : Fin 1 → Fin a) (y : Fin 1 → Fin b) :
    tile w 1 1 1 x y = basis (fun _ => (x 0,y 0) : Path a b 1) := by
  obtain ⟨i,j,e⟩ := w.exists_point x y
  rw [show i = 0 by omega,show j = 0 by omega] at e
  rw [tile_step,←e]
  simp [tile,initial,diff,rows,cols]
  rw [join_basis]
  congr 1
  funext k
  rw [show k = 0 by omega]
  simp

theorem initial_boundary (x : Fin 1 → Fin a) (y : Fin 1 → Fin b) :
    bd (Grid a b) 0 (basis (fun _ => (x 0,y 0) : Path a b 1)) =
      diff (initial a b) 1 1 x y := by
  rw [bd_basis];simp [initial,diff,rows,cols]
  congr 1
  funext i;exact Fin.elim0 i

theorem initial_empty (x : Fin 0 → Fin a) (y : Fin 2 → Fin b) :
    diff (initial a b) 0 2 x y = 0 := by
  simp [initial,diff,rows,cols,Fin.sum_univ_two]

theorem bd_tile (w : Pick a b) (n p q : ℕ) (x : Fin p → Fin a) (y : Fin q → Fin b)
    (e : p + q = n + 2) :
    bd (Grid a b) n (tile w (n+1) p q x y) = diff (tile w n) p q x y := by
  induction n generalizing p q with
  | zero =>
    change _ = diff (initial a b) p q x y
    cases p with
    | zero =>
      have : q = 2 := by omega
      subst q
      rw [initial_empty];simp [tile]
    | succ p =>
      cases q with
      | zero =>
        have : p = 1 := by omega
        subst p
        simp [tile,diff,rows,cols,initial]
      | succ q =>
        obtain ⟨rfl,rfl⟩ : p = 0 ∧ q = 0 := by omega
        rw [tile_start,initial_boundary]
  | succ n ih =>
    cases p with
    | zero => cases q <;> simp [tile,diff,rows,cols]
    | succ p =>
      cases q with
      | zero => simp [tile,diff,rows,cols]
      | succ q =>
        rw [tile_step,join_bd,diff_map]
        rw [diff_eq (g := diff (tile w n)) _ _ (by
          intro i j he u v
          exact ih i j u v (by omega))]
        rw [diff_diff]
        simp

end
end ProductVolume.Singular.Rectangle
