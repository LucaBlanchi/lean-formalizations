module

public import AiMath.QuantumQuerySimplexClassDecomposition

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

 theorem simplex_class_centered_outside {Ω κ : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype κ]
    (φ : Ω→κ→ℝ) (c : ℝ)
    (hgram : ∀x y,φ x ⬝ᵥφ y=(if x=y then 1 else -c))
    (A : Finset Ω) (hA : A.Nonempty) (x y : Ω) (hx : x∈A) (hy : y∉A) :
    (φ x-(A.card:ℝ)⁻¹ •simplexClassSum φ A) ⬝ᵥφ y=0 := by
  have ha : (A.card:ℝ)≠0 := by exact_mod_cast hA.card_pos.ne'
  have hxy : x≠y := fun h=>hy (h ▸ hx)
  rw [sub_dotProduct,smul_dotProduct,hgram x y,if_neg hxy,
    simplex_class_sum_inner φ c hgram A y,if_neg hy]
  simp only [smul_eq_mul]
  field_simp [ha]
  ring

/-- The two within-class difference spaces are orthogonal. -/
theorem simplex_classes_centered_orthogonal {Ω κ : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype κ]
    (φ : Ω→κ→ℝ) (c : ℝ)
    (hgram : ∀x y,φ x ⬝ᵥφ y=(if x=y then 1 else -c))
    (A B : Finset Ω) (hA : A.Nonempty) (hAB : Disjoint A B)
    (x y : Ω) (hx : x∈A) (hy : y∈B) :
    (φ x-(A.card:ℝ)⁻¹ •simplexClassSum φ A) ⬝ᵥ
      (φ y-(B.card:ℝ)⁻¹ •simplexClassSum φ B)=0 := by
  have hout : ∀z∈B,z∉A := fun z hz ha=>Finset.disjoint_left.mp hAB ha hz
  have hh (z : Ω) (hz : z∈B) := simplex_class_centered_outside φ c hgram A hA x z hx (hout z hz)
  rw [dotProduct_sub,dotProduct_smul,hh y hy]
  have hs : (φ x-(A.card:ℝ)⁻¹ •simplexClassSum φ A) ⬝ᵥsimplexClassSum φ B=0 := by
    simp only [simplexClassSum,dotProduct_sum]
    exact Finset.sum_eq_zero (fun z hz=>hh z hz)
  rw [hs]
  simp

#print axioms simplex_classes_centered_orthogonal
end AiMath.Quantum
