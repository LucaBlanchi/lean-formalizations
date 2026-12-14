module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace AiMath.Quantum
open Matrix
open scoped BigOperators ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entrywise real part of a complex measurement effect. -/
def realEffect (G : Matrix ι ι ℂ) : Matrix ι ι ℝ := fun i j => (G i j).re

/-- Real inputs only see the entrywise real part of the effect. -/
theorem realEffect_quadratic (G : Matrix ι ι ℂ) (v : ι → ℝ) :
    v ⬝ᵥ (realEffect G *ᵥ v) =
      (star (fun i => (v i : ℂ)) ⬝ᵥ (G *ᵥ (fun i => (v i : ℂ)))).re := by
  simp only [dotProduct,Matrix.mulVec,Complex.re_sum,star_trivial,
    Pi.star_apply,Complex.star_def,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,realEffect]

/-- Every positive complex effect gives a positive real effect on real states. -/
theorem realEffect_posSemidef (G : Matrix ι ι ℂ) (hG : G.PosSemidef) :
    (realEffect G).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    have h := hG.isHermitian.apply i j
    simpa [realEffect] using congrArg Complex.re h
  · intro v
    simp only [star_trivial]
    rw [realEffect_quadratic]
    exact (Complex.nonneg_iff.mp (hG.dotProduct_mulVec_nonneg _)).1

/-- Passing to real effects preserves both halves of a binary POVM. -/
theorem realEffect_binary (G : Matrix ι ι ℂ)
    (hG : G.PosSemidef) (hI : (1-G).PosSemidef) :
    (realEffect G).PosSemidef ∧ (1-realEffect G).PosSemidef := by
  refine ⟨realEffect_posSemidef G hG,?_⟩
  have he : realEffect (1-G)=1-realEffect G := by
    ext i j
    by_cases h : i=j <;> simp [realEffect,h,Matrix.one_apply]
  rw [← he]
  exact realEffect_posSemidef _ hI

#print axioms realEffect_binary
end AiMath.Quantum
