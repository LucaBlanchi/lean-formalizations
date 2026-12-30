module

public import Proofs.OperatorDual
public import Proofs.OperatorPairing
public import Proofs.OperatorShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}

def form (A : Matrix ι ι ℝ) (v : ι → ℝ) := v ⬝ᵥ A *ᵥ v

structure Supports (f : ℝ → ℝ) (x : ι → ℝ) (A B : Matrix ι ι ℝ) : Prop where
  left : A.IsHermitian
  right : B.IsHermitian
  bound : ∀ t : ℝ, 0 ≤ t → ∀ v : ι → ℝ,
    0 ≤ form A v + t*form B v + f t*(∑ i, v i)^2
  exact_at : ∀ i, A i i + x i*B i i + f (x i) = 0

def coord (i : ι) : ι → ℝ := Pi.single i (1:ℝ)

theorem form_coord (A : Matrix ι ι ℝ) (i : ι) : form A (coord i) = A i i := by
  simp [form,coord]

theorem sum_coord (i : ι) : ∑ j, coord i j = 1 := by simp [coord]

variable {l m : Matrix ι ι ℝ →ₗ[ℝ] ℝ}

theorem Witness.bound (h : Witness f x l m) (t : ℝ) (ht : 0 ≤ t) (v : ι → ℝ) :
    0 ≤ form (coeffs l) v + t*form (coeffs m) v + f t*(∑ i, v i)^2 := by
  have hh : PosSemidef (vecMulVec v v) := by simpa using posSemidef_vecMulVec_self_star v
  have he := h.atom t ht _ hh
  rw [rank_pair,rank_pair] at he
  rw [sq,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simpa only [form,Finset.mul_sum,vecMulVec_apply] using he

theorem Witness.support (h : Witness f x l m) (hx : ∀ i, 0 < x i) :
    Supports f x (coeffs l) (coeffs m) := by
  refine ⟨sym_hermitian _,sym_hermitian _,h.bound,?_⟩
  have he : ∀ i, 0 ≤ coeffs l i i + x i*coeffs m i i + f (x i) := by
    intro i
    simpa [sum_coord,form_coord] using h.bound (x i) (hx i).le (coord i)
  have hh := h.tight
  rw [←diagonal_one,diagonal_pair,diagonal_pair] at hh
  simp only [one_mul,←sum_add_distrib] at hh
  exact fun i => le_antisymm ((single_le_sum (fun j _ => he j) (mem_univ i)).trans hh) (he i)

end Operator

end ManovaMoments
