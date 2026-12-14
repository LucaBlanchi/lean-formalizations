module

public import AiMath.QuantumQuerySimplexClassDecomposition
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

noncomputable def simplexOuterSum {Ω κ : Type*} [Fintype κ]
    (φ : Ω→κ→ℝ) (A : Finset Ω) : Matrix κ κ ℝ :=
  ∑x∈A,Matrix.vecMulVec (φ x) (φ x)

noncomputable def simplexCenteredFrame {Ω κ : Type*} [Fintype κ]
    (φ : Ω→κ→ℝ) (A : Finset Ω) : Matrix κ κ ℝ :=
  simplexOuterSum (fun x=>φ x-(A.card:ℝ)⁻¹ •simplexClassSum φ A) A

 theorem sum_centered_product {Ω : Type*} (A : Finset Ω) (hA : A.Nonempty)
    (f g : Ω→ℝ) :
    (∑x∈A,(f x-(∑y∈A,f y)/(A.card:ℝ))*(g x-(∑y∈A,g y)/(A.card:ℝ)))=
      (∑x∈A,f x*g x)-(∑x∈A,f x)*(∑x∈A,g x)/(A.card:ℝ) := by
  have ha : (A.card:ℝ)≠0 := by exact_mod_cast hA.card_pos.ne'
  calc
    _ = ∑x∈A,(f x*g x-((∑y∈A,g y)/(A.card:ℝ))*f x-
        ((∑y∈A,f y)/(A.card:ℝ))*g x+
        ((∑y∈A,f y)/(A.card:ℝ))*((∑y∈A,g y)/(A.card:ℝ))) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
        Finset.sum_const,nsmul_eq_mul]
      field_simp [ha]
      <;> ring

 theorem simplexCenteredFrame_eq {Ω κ : Type*} [Fintype κ]
    (φ : Ω→κ→ℝ) (A : Finset Ω) (hA : A.Nonempty) :
    simplexCenteredFrame φ A=simplexOuterSum φ A-
      (A.card:ℝ)⁻¹ •Matrix.vecMulVec (simplexClassSum φ A) (simplexClassSum φ A) := by
  ext i j
  have hs (i : κ) : simplexClassSum φ A i=∑x∈A,φ x i := by
    simp [simplexClassSum,Finset.sum_apply]
  simpa only [simplexCenteredFrame,simplexOuterSum,Matrix.sum_apply,Matrix.vecMulVec_apply,
    Matrix.sub_apply,Matrix.smul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hs,div_eq_mul_inv,
    mul_comm,mul_left_comm,mul_assoc] using sum_centered_product A hA (fun x=>φ x i) (fun x=>φ x j)

 theorem simplexOuterSum_posSemidef {Ω κ : Type*} [Fintype κ]
    (φ : Ω→κ→ℝ) (A : Finset Ω) : (simplexOuterSum φ A).PosSemidef := by
  apply Matrix.posSemidef_sum A
  intro x _
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (φ x)

 theorem simplexCenteredFrame_posSemidef {Ω κ : Type*} [Fintype κ]
    (φ : Ω→κ→ℝ) (A : Finset Ω) : (simplexCenteredFrame φ A).PosSemidef :=
  simplexOuterSum_posSemidef _ _

end AiMath.Quantum
