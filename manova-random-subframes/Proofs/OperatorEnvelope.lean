module

public import Proofs.OperatorRational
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

def objective (s r : ℝ) (a b c d : ι → ℝ) (t : ℝ) (v : ι → ℝ) :=
  s + ∑ i, (2*c i*v i+a i*(v i)^2) + t*(r+∑ i, (2*d i*v i+b i*(v i)^2))

omit [DecidableEq ι] in
theorem envelope (s r : ℝ) (a b c d : ι → ℝ) (ha : ∀ i, 0<a i) (hb : ∀ i, 0<b i) :
    ∃ g : ℝ → ℝ, Simple g ∧ ∀ t, 0 ≤ t →
      (∀ v, -g t ≤ objective s r a b c d t v) ∧ ∃ v, -g t = objective s r a b c d t v := by
  let g (t : ℝ) := -s+t*(-r) + ∑ i, ratio (a i) (b i) (c i) (d i) t
  refine ⟨g,(Simple.affine _ _).add (Simple.sum (g:=fun i => ratio (a i) (b i) (c i) (d i))
    (fun i => ratio_simple (ha i) (hb i) _ _)),?_⟩
  intro t ht
  constructor
  · intro v
    have hh := sum_le_sum (s:=univ) (fun i _ => square_lower (ha i) (hb i) ht (c i) (d i) (v i))
    rw [sum_neg_distrib,sum_add_distrib,←mul_sum] at hh
    unfold g objective; linarith
  let v := fun i => -(c i+t*d i)/(a i+t*b i)
  refine ⟨v,?_⟩
  have hh := sum_congr (s₁:=univ) rfl (fun i _ => square_equality (ha i) (hb i) ht (c i) (d i))
  rw [sum_neg_distrib,sum_add_distrib,←mul_sum] at hh
  unfold g objective v;linarith

end Operator

end ManovaMoments
