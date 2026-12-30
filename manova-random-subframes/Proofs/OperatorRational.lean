module

public import Proofs.ConvexLawBounds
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

def ratio (a b c d t : ℝ) := (c+t*d)^2/(a+t*b)

inductive Simple : (ℝ → ℝ) → Prop
  | affine (a b : ℝ) : Simple (fun t => a+t*b)
  | kernel {c ρ : ℝ} (hc : 0 ≤ c) (hr : 0 < ρ) :
      Simple (fun t => c*ConvexLaw.kernel ρ t)
  | add {f g : ℝ → ℝ} (hf : Simple f) (hg : Simple g) : Simple (fun t => f t+g t)
  | congr {f g : ℝ → ℝ} (hf : Simple f) (he : ∀ t, 0 ≤ t → f t = g t) : Simple g

omit [DecidableEq ι] in
theorem Simple.sum {g : ι → ℝ → ℝ} (hg : ∀ i, Simple (g i)) :
    Simple (fun t => ∑ i, g i t) := by
  classical
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using affine 0 0
  | @insert i s hi ih => simp only [sum_insert hi]; exact (hg i).add ih

theorem ratio_simple {b : ℝ} (ha : 0<a) (hb : 0<b) (c d : ℝ) :
    Simple (ratio a b c d) := by
  refine ((Simple.affine (2*c*d/b-a*d^2/b^2) (d^2/b)).add
    (Simple.kernel (c:=(c-a*d/b)^2/a) (by positivity) (div_pos hb ha))).congr ?_
  intro t ht
  unfold ratio ConvexLaw.kernel
  field_simp
  ring

theorem square_lower {b : ℝ} (ha : 0<a) (hb : 0<b) (ht : 0 ≤ t) (c d y : ℝ) :
    -(ratio a b c d t) ≤ 2*c*y+a*y^2+t*(2*d*y+b*y^2) := by
  rw [ratio,←neg_div,div_le_iff₀ (by positivity : 0<a+t*b)]
  nlinarith only [sq_nonneg (c+t*d+(a+t*b)*y)]

theorem square_equality {b : ℝ} (ha : 0<a) (hb : 0<b) (ht : 0 ≤ t) (c d : ℝ) :
    let y := -(c+t*d)/(a+t*b);
    -(ratio a b c d t) = 2*c*y+a*y^2+t*(2*d*y+b*y^2) := by
  dsimp only [ratio];field_simp;ring

end Operator

end ManovaMoments
