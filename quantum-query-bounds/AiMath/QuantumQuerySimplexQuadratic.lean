module

public import AiMath.QuantumQuerySimplexPOVM

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

 theorem outer_self_quadratic {κ : Type*} [Fintype κ] (s v : κ→ℝ) :
    v ⬝ᵥ(Matrix.vecMulVec s s*ᵥv)=(s ⬝ᵥv)^2 := by
  rw [Matrix.vecMulVec_mulVec,dotProduct_smul,op_smul_eq_smul,smul_eq_mul,dotProduct_comm v s,pow_two]

 theorem simplexOuterSum_quadratic {Ω κ : Type*} [Fintype κ]
    (φ : Ω→κ→ℝ) (A : Finset Ω) (v : κ→ℝ) :
    v ⬝ᵥ(simplexOuterSum φ A*ᵥv)=∑x∈A,(φ x ⬝ᵥv)^2 := by
  rw [simplexOuterSum,Matrix.sum_mulVec,dotProduct_sum]
  exact Finset.sum_congr rfl fun x _=>outer_self_quadratic (φ x) v

 theorem simplex_gram_square_sum {Ω κ : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype κ]
    (φ : Ω→κ→ℝ) (c : ℝ)
    (hg : ∀x y,φ x ⬝ᵥφ y=(if x=y then 1 else -c))
    (A : Finset Ω) (y : Ω) :
    (∑x∈A,(φ x ⬝ᵥφ y)^2)=
      (if y∈A then 1-c^2 else 0)+(A.card:ℝ)*c^2 := by
  have he (x : Ω) : (φ x ⬝ᵥφ y)^2=(if x=y then 1-c^2 else 0)+c^2 := by
    rw [hg]
    by_cases h : x=y <;> simp [h] <;>ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq']
  simp only [Finset.sum_const,nsmul_eq_mul]

 theorem simplex_full_frame_quadratic {Ω κ : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype κ]
    (φ : Ω→κ→ℝ) (hN : 1<(Fintype.card Ω:ℝ))
    (hg : ∀x y,φ x ⬝ᵥφ y=(if x=y then 1 else -(1/((Fintype.card Ω:ℝ)-1)))) (y : Ω) :
    φ y ⬝ᵥ(((((Fintype.card Ω:ℝ)-1)/(Fintype.card Ω:ℝ)) •
      simplexOuterSum φ Finset.univ)*ᵥφ y)=1 := by
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,simplexOuterSum_quadratic,
    simplex_gram_square_sum φ _ hg]
  simp only [Finset.mem_univ,ite_true,Finset.card_univ]
  have hn : (Fintype.card Ω:ℝ)≠0 := by linarith
  have hnm : (Fintype.card Ω:ℝ)-1≠0 := by linarith
  field_simp [hn,hnm]
  <;>ring

end AiMath.Quantum
