module

public import Proofs.Greedy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Binary
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n d r k : ℕ}

variable {M : Type} [AddCommMonoid M]

def tri (n : ℕ) (f : ℕ → ℕ → M) :=
  ∑ d ∈ range n, ∑ i ∈ range (n-d), f i (i+d)

theorem tri_step (n : ℕ) (f : ℕ → ℕ → M) :
    tri (n+1) f = tri n f + ∑ i ∈ range (n+1), f i n := by
  have he (j) (hj : j ∈ range (n+1)) :
      (∑ i ∈ range (n+1-j), f i (i+j)) =
        (∑ i ∈ range (n-j), f i (i+j)) + f (n-j) n := by
    have hh := mem_range.mp hj
    rw [show n+1-j=n-j+1 by omega,sum_range_succ,show n-j+j=n by omega]
  rw [tri,tri,sum_congr rfl he,sum_add_distrib]
  congr 1
  · rw [sum_range_succ];simp
  conv_rhs => rw [←sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [show n+1-1-i=n-i by omega]

theorem square_split (n : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ range n, ∑ j ∈ range n, f i j) + (∑ i ∈ range n, f i i) =
      tri n f + tri n (fun i j => f j i) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [tri_step,tri_step,sum_range_succ,sum_range_succ (fun i => f i i)]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    calc
      _ = ((∑ i ∈ range n, ∑ j ∈ range n, f i j) + (∑ i ∈ range n, f i i)) +
        ((∑ i ∈ range n, f i n)+ (∑ j ∈ range n, f n j) + f n n + f n n) := by ac_rfl
      _ = _ := by rw [ih];ac_rfl

end Binary

end ManovaMoments
