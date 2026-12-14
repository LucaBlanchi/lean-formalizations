module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

/-- A bound for the Gram matrix of selected rows bounds the corresponding
principal block of the dual Gram matrix. This is the finite Cauchy--Schwarz
transfer used after the MSS frame partition. -/
theorem selected_rows_dual_gram_bound
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (U : Matrix ι κ ℝ) (A : Finset ι) (c : ℝ) (hc : 0≤c)
    (hframe : ∀y:κ→ℝ,(∑i∈A,((U*ᵥy) i)^2)≤c*(∑j,(y j)^2))
    (v : ι→ℝ) (hv : ∀i∉A,v i=0) :
    dotProduct v ((U*U.transpose)*ᵥv)≤c*dotProduct v v := by
  let y := U.transpose*ᵥv
  let m := ∑j,(y j)^2
  let t := ∑i∈A,(v i)^2
  have hy : dotProduct v (U*ᵥy)=m := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
    simp [y,m,dotProduct,pow_two]
  have hs : (∑i∈A,v i*(U*ᵥy) i)=m := by
    rw [←hy]
    exact Finset.sum_subset (Finset.subset_univ A)
      (fun i _ hi=>by rw [hv i hi]; simp)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A v (U*ᵥy)
  rw [hs] at hcs
  have htm : m^2≤t*(c*m) :=
    hcs.trans (mul_le_mul_of_nonneg_left (hframe y)
      (Finset.sum_nonneg fun _ _=>sq_nonneg _))
  have hm : 0≤m := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have ht : 0≤t := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hbound : m≤c*t := by
    by_cases hz : m=0
    · rw [hz]; exact mul_nonneg hc ht
    · have hpos : 0<m := lt_of_le_of_ne hm (Ne.symm hz)
      have hp : m*m≤(c*t)*m := by nlinarith only [htm]
      exact le_of_mul_le_mul_right hp hpos
  have htfull : t=dotProduct v v := by
    dsimp [t,dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ A)
      (fun i _ hi=>by rw [hv i hi]; simp)]
    exact Finset.sum_congr rfl fun _ _=>pow_two _
  rw [←Matrix.mulVec_mulVec]
  change dotProduct v (U*ᵥy)≤c*dotProduct v v
  rw [hy,←htfull]
  exact hbound

#print axioms selected_rows_dual_gram_bound
end AiMath.Quantum
