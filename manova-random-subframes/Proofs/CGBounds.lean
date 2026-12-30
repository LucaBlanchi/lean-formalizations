module

public import Proofs.CGPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace CG
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {A : Mat ι} {K ρ η : ℝ} {x y u v p r b : ι → ℂ}

structure Bounds (A : Mat ι) (K : ℝ) : Prop where
  sym : A.IsHermitian
  one : 1 ≤ K
  low : ∀ x, pair x x ≤ cost A x
  high : ∀ x, cost A x ≤ K*pair x x

theorem cost_pos (h : Bounds A K) (x : ι → ℂ) : 0 ≤ cost A x :=
  (pair_pos _).trans (h.low x)

theorem cost_ne (h : Bounds A K) (hx : x ≠ 0) : 0 < cost A x :=
  (pair_ne hx).trans_le (h.low x)

theorem cost_sub (ha : A.IsHermitian) (x y : ι → ℂ) :
    cost A (x-y) = cost A x+cost A y-2*pair y (A *ᵥ x) := by
  rw [cost,mulVec_sub,pair_sub,pair_sub',pair_sub',symm ha x y]
  unfold cost;ring

theorem cost_scale (A : Mat ι) (x : ι → ℂ) (t : ℝ) :
    cost A ((t:ℂ) • x) = t^2*cost A x := by
  rw [cost,cost,mulVec_smul,pair_scale,pair_scale']
  ring

theorem residual_bound (h : Bounds A K) (x : ι → ℂ) :
    cost A x ≤ pair (A *ᵥ x) (A *ᵥ x) := by
  have hh := pair_pos (x - A *ᵥ x)
  rw [pair_sub,pair_sub',pair_sub',swap (A *ᵥ x) x] at hh
  have he := h.low x
  unfold cost at *
  linarith

theorem direction_bound (h : Bounds A K) (hh : pair r (A *ᵥ p) = cost A p) :
    cost A p ≤ K*pair r r := by
  have he := cost_pos h (p-r)
  rw [cost_sub h.sym,hh] at he
  linarith only [he,h.high r]

theorem decrease (h : Bounds A K) (y : ι → ℂ)
    (hy : r=A *ᵥ y) (hr : pair r p = pair r r) (hp : pair r (A *ᵥ p) = cost A p) :
    cost A (y-((pair r r/cost A p:ℝ):ℂ) • p) ≤ (1-1/K)*cost A y := by
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one h.one
  have hh := residual_bound h y
  rw [←hy] at hh
  have he := cost_pos h y
  by_cases hu : r=0
  · have hh' : pair r r = 0 := by simp [hu,pair]
    rw [hh',zero_div,Complex.ofReal_zero,zero_smul,sub_zero]
    rw [show cost A y=0 by linarith,mul_zero]
  have hw := pair_ne hu
  have hv : p ≠ 0 := by
    intro ht
    rw [ht,show pair r 0=0 by simp [pair]] at hr
    linarith
  have hp' := cost_ne h hv
  rw [cost_sub h.sym,cost_scale,pair_scale',←hy,swap p r,hr]
  have ht := direction_bound h hp
  have hc := mul_le_mul hh ht hp'.le hw.le
  field_simp
  linarith only [hc]


end CG

end ManovaMoments
