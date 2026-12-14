module

public import AiMath.QuantumQuerySimplexClasses
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

 theorem regular_simplex_sum_zero {Ω κ : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype κ]
    (φ : Ω→κ→ℝ) (hN : 1<(Fintype.card Ω:ℝ))
    (hgram : ∀x y,φ x ⬝ᵥφ y=
      (if x=y then 1 else -(1/((Fintype.card Ω:ℝ)-1)))) :
    (∑x,φ x)=0 := by
  have hh := simplex_class_sum_square_standard φ hN hgram Finset.univ
  simp only [Finset.card_univ,sub_self,mul_zero,zero_div,simplexClassSum] at hh
  exact dotProduct_self_eq_zero.mp hh

 theorem simplex_class_complement_sum {Ω κ : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype κ]
    (φ : Ω→κ→ℝ) (hz : (∑x,φ x)=0) (A : Finset Ω) :
    simplexClassSum φ Aᶜ= -simplexClassSum φ A := by
  have hh := Finset.sum_add_sum_compl A (fun x=>φ x)
  rw [hz] at hh
  exact eq_neg_of_add_eq_zero_right hh

/-- The within-class difference vectors are orthogonal to the common line. -/
theorem simplex_class_centered_orthogonal {Ω κ : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype κ]
    (φ : Ω→κ→ℝ) (c : ℝ)
    (hgram : ∀x y,φ x ⬝ᵥφ y=(if x=y then 1 else -c))
    (A : Finset Ω) (hA : A.Nonempty) (y : Ω) (hy : y∈A) :
    simplexClassSum φ A ⬝ᵥ
      (φ y-(A.card:ℝ)⁻¹ •simplexClassSum φ A)=0 := by
  have ha : (A.card:ℝ)≠0 := by exact_mod_cast hA.card_pos.ne'
  rw [dotProduct_sub,dotProduct_smul,simplex_class_sum_inner φ c hgram A y,
    simplex_class_sum_square φ c hgram A,if_pos hy]
  simp only [smul_eq_mul]
  field_simp [ha]
  ring

#print axioms regular_simplex_sum_zero
#print axioms simplex_class_centered_orthogonal
end AiMath.Quantum
