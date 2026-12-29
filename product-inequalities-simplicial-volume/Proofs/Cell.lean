module

public import Proofs.Growth
public import Proofs.Leibniz

@[expose] public section
open Finset
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {p q n : ℕ}

/-- A relative test cocycle on a grid, with both axes now unpaired. -/
structure Relative (F : Path p q n → ℝ) (T : ℝ) : Prop where
  bound : ∀ u, |F u| ≤ T
  row : ∀ (i : Fin p) u, (∀ a, (u a).1 ≠ i) → F u = 0
  col : ∀ (j : Fin q) u, (∀ a, (u a).2 ≠ j) → F u = 0
  closed : ∀ u : Path p q (n+1), (∑ i : Fin (n+1), (-1:ℝ)^i.val * F (u ∘ i.succAbove)) = 0

def newRow (a : Fin q) (u : Path p q n) : Path (p+1) q (n+1) :=
  Fin.cons (0,a) (fun i => ((u i).1.succ,(u i).2))

/-- The order on edges is reverse leaf attachment. The last parameter
is the orientation character with respect to the product. -/
inductive Cell : {p q n : ℕ} → Path (p+1) (q+1) (n+1) → ℝ → Prop
  | start : Cell (fun _ => (0,0) : Path 1 1 1) 1
  | row {p q n : ℕ} {u : Path (p+1) (q+1) (n+1)} {s : ℝ} (j : Fin (q+1)) :
      Cell u s → Cell (newRow j u) s
  | col {p q n : ℕ} {u : Path (p+1) (q+1) (n+1)} {s : ℝ} (i : Fin (p+1)) :
      Cell u s → Cell (fresh i u) ((-1:ℝ)^p*s)

theorem Cell.size {u : Path (p+1) (q+1) (n+1)} {s : ℝ} (e : Cell u s) :
    n = p+q := by
  induction e <;> omega

theorem Relative.closed_lin {F : Path p q n → ℝ} {T : ℝ} (h : Relative F T)
    (z : Box p q (n+1)) : lin F (bd (Grid p q) n z) = 0 := by
  induction z using Chain.linear_induction with
  | hz => simp
  | hs x y hx hy => simp only [map_add,hx,hy,add_zero]
  | hm c x hx => simp only [map_smul,hx,smul_zero]
  | hb a =>
    rw [bd_basis,map_sum]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (h.closed a)
    rw [map_smul,smul_eq_mul,lin_basis]


end
end ProductVolume.Singular
