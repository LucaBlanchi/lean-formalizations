module

public import AiMath.QuantumQueryErrorCompression
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open Matrix

/-- The literal Euclidean operator norm controls a real matrix quadratic form. -/
theorem quadratic_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (β : ℝ) (hM : ‖M‖ ≤ β) (v : ι → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ β * (v ⬝ᵥ v) := by
  let x : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm v
  let y : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm (M *ᵥ v)
  have hxy : ⟪x,y⟫_ℝ ≤ β*‖x‖^2 := by
    calc
      _ ≤ ‖x‖*‖y‖ := real_inner_le_norm x y
      _ ≤ ‖x‖*(‖M‖*‖x‖) := mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec x) (norm_nonneg x)
      _ = ‖M‖*‖x‖^2 := by ring
      _ ≤ β*‖x‖^2 := mul_le_mul_of_nonneg_right hM (sq_nonneg ‖x‖)
  have hinner : ⟪x,y⟫_ℝ = v ⬝ᵥ (M *ᵥ v) := by
    simp [x,y,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  have hnorm : ‖x‖^2 = v ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq]
    change v ⬝ᵥ star v = v ⬝ᵥ v
    simp
  rwa [hinner,hnorm] at hxy

/-- The principal-submatrix norm hypothesis in the paper entails precisely
the supported quadratic bound consumed by the restriction proof. -/
theorem principal_quadratic_of_norm {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (A : Finset Ω) (β : ℝ)
    (hA : ‖P.submatrix ((↑) : A → Ω) ((↑) : A → Ω)‖ ≤ β)
    (v : Ω → ℝ) (hv : ∀ x ∉ A, v x=0) :
    v ⬝ᵥ (P *ᵥ v) ≤ β*(v ⬝ᵥ v) := by
  have hinner (x : Ω) : (∑ y, P x y*v y) = ∑ y ∈ A, P x y*v y := by
    symm
    apply Finset.sum_subset (Finset.subset_univ A)
    intro y hy hyn
    simp [hv y hyn]
  have hdot : v ⬝ᵥ (P *ᵥ v) = ∑ x ∈ A,v x*(∑ y ∈ A,P x y*v y) := by
    simp only [dotProduct,Matrix.mulVec,hinner]
    symm
    apply Finset.sum_subset (Finset.subset_univ A)
    intro x hx hxn
    simp [hv x hxn]
  have hvv : v ⬝ᵥ v = ∑ x ∈ A,v x*v x := by
    simp only [dotProduct]
    symm
    apply Finset.sum_subset (Finset.subset_univ A)
    intro x hx hxn
    simp [hv x hxn]
  have hh := quadratic_le_l2_opNorm (P.submatrix ((↑) : A → Ω) ((↑) : A → Ω)) β hA
    (fun x : A => v x)
  change (∑ x : A,v x*(∑ y : A,P x y*v y)) ≤ β*(∑ x : A,v x*v x) at hh
  have hsumInner (x : Ω) : (∑ y : A,P x y*v y) = ∑ y ∈ A,P x y*v y :=
    Finset.sum_coe_sort A (fun y => P x y*v y)
  simp_rw [hsumInner] at hh
  rw [Finset.sum_coe_sort A (fun x => v x*(∑ y ∈ A,P x y*v y)),
    Finset.sum_coe_sort A (fun x => v x*v x)] at hh
  rwa [hdot,hvv]

/-- The manuscript compression bound for the actual optimal query error,
with exactly its principal-submatrix Euclidean norm hypothesis. -/
theorem quantumError_compression_norm (n q : ℕ) (A : Finset (Cube n)) (β : ℝ)
    (hβ : 0 ≤ β) (hβ1 : β < 1) (hA : A.Nonempty)
    (hprincipal : ‖(cutoffMatrix n q).submatrix ((↑) : A → Cube n) ((↑) : A → Cube n)‖ ≤ β) :
    (1-β)*(A.card : ℝ) /
      ((1-β)*(A.card : ℝ)+β*((Fintype.card (Cube n) : ℝ)-A.card)) ≤
        quantumError n q (fun x => decide (x ∈ A)) := by
  exact quantumError_compression n q A β hβ hβ1 hA
    (fun v hv => principal_quadratic_of_norm (cutoffMatrix n q) A β hprincipal v hv)

#print axioms quantumError_compression_norm
end AiMath.Quantum
