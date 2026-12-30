module

public import Proofs.CGBounds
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

/-- Zero-start conjugate gradients in exact arithmetic. Once the residual
vanishes, the totalized divisions keep the iterate fixed. -/
def step (A : Mat ι) (s : (ι → ℂ) × (ι → ℂ) × (ι → ℂ)) :=
  let α := pair s.2.1 s.2.1 / cost A s.2.2
  let r := s.2.1 - (α:ℂ) • (A *ᵥ s.2.2)
  let β := pair r r / pair s.2.1 s.2.1
  (s.1 + (α:ℂ) • s.2.2, r, r + (β:ℂ) • s.2.2)

def run (A : Mat ι) (b : ι → ℂ) (j : ℕ) := (step A)^[j] (0,b,b)

theorem conjugate (h : Bounds A K)
    (hr : pair r p = pair r r) (hp : pair r (A *ᵥ p) = cost A p)
    (hu : u = r - ((pair r r/cost A p:ℝ):ℂ) • (A *ᵥ p))
    (hv : v = u + ((pair u u/pair r r:ℝ):ℂ) • p) :
    pair u v = pair u u ∧ pair u (A *ᵥ v) = cost A v := by
  by_cases hh : r = 0
  · simp [hh,pair] at hu
    simp [hu,pair] at hv
    simp [hu,hv,pair,cost]
  have hw := pair_ne hh
  have hn : p ≠ 0 := by
    intro ht
    rw [ht,show pair r 0=0 by simp [pair]] at hr
    linarith
  have hc := cost_ne h hn
  have hu₁ : pair u p = 0 := by
    rw [hu,pair_sub',pair_scale',hr,swap (A *ᵥ p) p,←cost,div_mul_cancel₀ _ hc.ne',sub_self]
  have hu₂ : pair u r = 0 := by
    rw [hu,pair_sub',pair_scale',swap (A *ᵥ p) r,hp,div_mul_cancel₀ _ hc.ne',sub_self]
  have hu₃ : pair u u = -(pair r r/cost A p)*pair u (A *ᵥ p) := by
    calc pair u u = pair u (r-((pair r r/cost A p:ℝ):ℂ) • (A *ᵥ p)) := congrArg (pair u) hu
         _ = _ := by rw [pair_sub,pair_scale,hu₂];ring
  have hv₁ : pair v (A *ᵥ p) = 0 := by
    rw [hv,pair_add',pair_scale',←cost,hu₃]
    field_simp
    ring
  constructor
  · rw [hv,pair_add,pair_scale,hu₁,mul_zero,add_zero]
  calc pair u (A *ᵥ v) = pair v (A *ᵥ u) := symm h.sym _ _
       _ = pair v (A *ᵥ (u+((pair u u/pair r r:ℝ):ℂ) • p)) := by
         rw [mulVec_add,mulVec_smul,pair_add,pair_scale,hv₁,mul_zero,add_zero]
       _ = cost A v := by rw [←hv,cost]


end CG

end ManovaMoments
