module

public import AiMath.QuantumQuerySimplexGram

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- The actual simplex frame operator is the concrete cutoff projection. -/
theorem simplexColumn_frame (n : ℕ) (y z : Cube n) :
    retainedFraction n (n-1)*∑x,simplexColumn n x y*simplexColumn n x z=
      cutoffMatrix n (n-1) y z := by
  have hα := retainedFraction_pos n (n-1)
  have hs := Real.sq_sqrt hα.le
  have hs0 : Real.sqrt (retainedFraction n (n-1))≠0 := (Real.sqrt_pos.mpr hα).ne'
  have hpoint (x : Cube n) :
      retainedFraction n (n-1)*(simplexColumn n x y*simplexColumn n x z)=
        cutoffMatrix n (n-1) y x*cutoffMatrix n (n-1) x z := by
    have hsign := walsh_sq Finset.univ x
    have hsym := (cutoffKernel_isSymm n (n-1)).apply x z
    unfold simplexColumn
    field_simp [hs0]
    rw [hs]
    rw [←hsym]
    calc
      _ = (walsh Finset.univ x*walsh Finset.univ x)*
        (cutoffMatrix n (n-1) y x*cutoffMatrix n (n-1) z x*retainedFraction n (n-1)) := by ring
      _ = _ := by rw [hsign]; ring
  rw [Finset.mul_sum]
  simp_rw [hpoint]
  have hh := congrArg (fun M : Matrix (Cube n) (Cube n) ℝ=>M y z)
    (cutoffKernel_idempotent n (n-1))
  exact hh

#print axioms simplexColumn_frame
end AiMath.Quantum
