module

public import AiMath.QuantumQuerySimplexStates

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def simplexClassSum {Ω κ : Type*} [Fintype κ]
    (φ : Ω→κ→ℝ) (A : Finset Ω) : κ→ℝ := ∑x∈A,φ x

/-- Inner products with a class sum, derived only from the regular-simplex
Gram matrix. No measurement or exact-query classification is assumed. -/
theorem simplex_class_sum_inner {Ω κ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype κ]
    (φ : Ω→κ→ℝ) (c : ℝ)
    (hgram : ∀x y,φ x ⬝ᵥφ y=(if x=y then 1 else -c))
    (A : Finset Ω) (y : Ω) :
    simplexClassSum φ A ⬝ᵥφ y=(if y∈A then 1+c else 0)-c*A.card := by
  have hg (x : Ω) : φ x ⬝ᵥφ y=(if x=y then 1+c else 0)-c := by
    rw [hgram]
    by_cases h : x=y <;> simp [h]
  simp only [simplexClassSum,sum_dotProduct,hg,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul]
  rw [Finset.sum_ite_eq']
  ring

 theorem simplex_class_sum_square {Ω κ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype κ]
    (φ : Ω→κ→ℝ) (c : ℝ)
    (hgram : ∀x y,φ x ⬝ᵥφ y=(if x=y then 1 else -c))
    (A : Finset Ω) :
    simplexClassSum φ A ⬝ᵥsimplexClassSum φ A=
      (A.card:ℝ)*(1+c-c*A.card) := by
  unfold simplexClassSum
  rw [dotProduct_sum]
  calc
    _ = ∑y∈A,(1+c-c*(A.card:ℝ)) := by
      apply Finset.sum_congr rfl
      intro y hy
      change simplexClassSum φ A ⬝ᵥφ y=_
      rw [simplex_class_sum_inner φ c hgram A y,if_pos hy]
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]

 theorem simplex_class_sum_square_standard {Ω κ : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype κ]
    (φ : Ω→κ→ℝ) (hN : 1<(Fintype.card Ω:ℝ))
    (hgram : ∀x y,φ x ⬝ᵥφ y=
      (if x=y then 1 else -(1/((Fintype.card Ω:ℝ)-1)))) (A : Finset Ω) :
    simplexClassSum φ A ⬝ᵥsimplexClassSum φ A=
      (A.card:ℝ)*((Fintype.card Ω:ℝ)-A.card)/((Fintype.card Ω:ℝ)-1) := by
  rw [simplex_class_sum_square φ _ hgram]
  field_simp [show (Fintype.card Ω:ℝ)-1≠0 by linarith]
  ring

#print axioms simplex_class_sum_square_standard
end AiMath.Quantum
