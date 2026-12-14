module

public import AiMath.QuantumQueryErrorCompression
public import AiMath.QuantumQueryInterrogationUpper

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

 theorem singleton_supported_quadratic {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (x₀ : Ω) (v : Ω → ℝ)
    (hv : ∀x,x∉({x₀}:Finset Ω)→v x=0) :
    v ⬝ᵥ(P*ᵥv)=P x₀ x₀*(v ⬝ᵥv) := by
  have hz : ∀x,x≠x₀→v x=0 := by simpa using hv
  have hsum (g : Ω→ℝ) : (∑x,g x*v x)=g x₀*v x₀ := by
    apply Finset.sum_eq_single x₀
    · intro x hx hne
      rw [hz x hne,mul_zero]
    · simp
  have houter : (∑x,v x*(∑y,P x y*v y))=v x₀*(∑y,P x₀ y*v y) := by
    apply Finset.sum_eq_single x₀
    · intro x hx hne
      rw [hz x hne,zero_mul]
    · simp
  simp only [dotProduct,Matrix.mulVec]
  rw [houter,hsum,hsum]
  ring

/-- The singleton obstruction is already an exact specialization of the
physical compression lemma. It needs no classification of exact algorithms. -/
theorem quantumError_singleton_lower (n q : ℕ) (x₀ : Cube n)
    (hα : retainedFraction n q<1) :
    (1-retainedFraction n q)/
      ((1-retainedFraction n q)+retainedFraction n q*((Fintype.card (Cube n):ℝ)-1))≤
      quantumError n q (fun x=>decide (x=x₀)) := by
  have hα0 : 0≤retainedFraction n q := (retainedFraction_pos n q).le
  have hh := quantumError_compression n q {x₀} (retainedFraction n q) hα0 hα
    (Finset.singleton_nonempty x₀) (fun v hv=>?_)
  · simpa only [Finset.card_singleton,Nat.cast_one,mul_one,Finset.mem_singleton] using hh
  · rw [singleton_supported_quadratic (cutoffMatrix n q) x₀ v hv]
    have hd : cutoffMatrix n q x₀ x₀=retainedFraction n q := cutoffKernel_diagonal n q x₀
    rw [hd]

#print axioms quantumError_singleton_lower
end AiMath.Quantum
