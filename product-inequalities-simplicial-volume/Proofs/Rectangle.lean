module

public import Proofs.Cell

@[expose] public section
open Finset
namespace ProductVolume.Singular.Rectangle
noncomputable section
open Chain

variable {a b p q n : ℕ} {E D : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup D] [Module ℝ D]

/-- A chain-valued assignment to every indexed subrectangle of a grid. -/
abbrev Field (a b : ℕ) (E : Type) := ∀ p q : ℕ, (Fin p → Fin a) → (Fin q → Fin b) → E

def rows (f : Field a b E) : Field a b E
  | 0,_,_,_ => 0
  | p+1,q,x,y => ∑ i : Fin (p+1), (-1:ℝ)^i.val • f p q (x ∘ i.succAbove) y

def cols (f : Field a b E) : Field a b E
  | _,0,_,_ => 0
  | p,q+1,x,y => ∑ j : Fin (q+1), (-1:ℝ)^j.val • f p q x (y ∘ j.succAbove)

def diff (f : Field a b E) : Field a b E := fun p q x y =>
  rows f p q x y + (-1:ℝ)^(p+1) • cols f p q x y

theorem rows_rows (f : Field a b E) : rows (rows f) = 0 := by
  funext p q x y
  cases p with
  | zero => rfl
  | succ p =>
    cases p with
    | zero => simp [rows]
    | succ p =>
      simp only [rows,Finset.smul_sum]
      exact cancel_faces (n := p) (fun u => f p q (x ∘ u) y)

theorem cols_cols (f : Field a b E) : cols (cols f) = 0 := by
  funext p q x y
  cases q with
  | zero => rfl
  | succ q =>
    cases q with
    | zero => simp [cols]
    | succ q =>
      simp only [cols,Finset.smul_sum]
      exact cancel_faces (n := q) (fun u => f p q x (y ∘ u))

theorem cols_rows (f : Field a b E) : cols (rows f) = rows (cols f) := by
  funext p q x y
  cases p <;> cases q <;> simp [cols,rows,Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem diff_diff (f : Field a b E) : diff (diff f) = 0 := by
  have E1 (p q : ℕ) (x : Fin p → Fin a) (y : Fin q → Fin b) :
      rows (diff f) p q x y = rows (rows f) p q x y +
        (-1:ℝ)^p • rows (cols f) p q x y := by
    cases p with
    | zero => simp [rows]
    | succ p =>
      simp only [rows,diff,smul_add,sum_add_distrib,Finset.smul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => smul_comm _ _ _
  have E2 (p q : ℕ) (x : Fin p → Fin a) (y : Fin q → Fin b) :
      cols (diff f) p q x y = cols (rows f) p q x y +
        (-1:ℝ)^(p+1) • cols (cols f) p q x y := by
    cases q with
    | zero => simp [cols]
    | succ q =>
      simp only [cols,diff,smul_add,sum_add_distrib,Finset.smul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => smul_comm _ _ _
  funext p q x y
  rw [diff,E1,E2,rows_rows,cols_cols,cols_rows,pow_succ]
  simp

theorem diff_sub (f g : Field a b E) : diff (f-g) = diff f - diff g := by
  funext p q x y
  cases p <;> cases q <;> simp [diff,rows,cols,smul_sub,sum_sub_distrib]; abel

theorem diff_map (L : E →ₗ[ℝ] D) (f : Field a b E)
    (x : Fin p → Fin a) (y : Fin q → Fin b) :
    L (diff f p q x y) = diff (fun i j r c => L (f i j r c)) p q x y := by
  cases p <;> cases q <;> simp [diff,rows,cols]

/-- Local comparison: only the assignments on facets matter. -/
theorem diff_eq {f g : Field a b E} (x : Fin p → Fin a) (y : Fin q → Fin b)
    (h : ∀ i j, i+j+1 = p+q → ∀ u v, f i j u v = g i j u v) :
    diff f p q x y = diff g p q x y := by
  unfold diff
  congr 1
  · cases p with
    | zero => rfl
    | succ p =>
      simp only [rows,h p q (by omega)]
  · cases q with
    | zero => rfl
    | succ q =>
      simp only [cols,h p q (by omega)]

end
end ProductVolume.Singular.Rectangle
