module

public import AiMath.QuantumQuerySimplexKernel
public import AiMath.QuantumQueryProjectionState

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def simplexColumn (n : ℕ) (x y : Cube n) : ℝ :=
  walsh Finset.univ x*cutoffMatrix n (n-1) y x/Real.sqrt (retainedFraction n (n-1))

 theorem simplexColumn_physical_output (n : ℕ) (x y : Cube n) :
    simplexColumn n x y=walsh Finset.univ x*realInterrogationOutput n (n-1) x y := by
  rw [realInterrogationOutput_projection_normalized]
  unfold simplexColumn retainedFraction cutoffMatrix
  ring

 theorem projection_columns_inner {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (hPs : P.IsSymm) (hPi : P*P=P) (x z : Ω) :
    (∑y,P y x*P y z)=P x z := by
  have hh := congrArg (fun M : Matrix Ω Ω ℝ=>M x z) hPi
  rw [Matrix.mul_apply] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro y hy
  rw [hPs.apply]

 theorem simplexColumn_inner_kernel (n : ℕ) (x z : Cube n) :
    (∑y,simplexColumn n x y*simplexColumn n z y)=
      (walsh Finset.univ x*walsh Finset.univ z/retainedFraction n (n-1))*
        cutoffMatrix n (n-1) x z := by
  have hα := retainedFraction_pos n (n-1)
  have hs := Real.sq_sqrt hα.le
  have hs0 : Real.sqrt (retainedFraction n (n-1))≠0 := (Real.sqrt_pos.mpr hα).ne'
  calc
    _ = (walsh Finset.univ x*walsh Finset.univ z/retainedFraction n (n-1))*
      ∑y,cutoffMatrix n (n-1) y x*cutoffMatrix n (n-1) y z := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        unfold simplexColumn
        field_simp [hs0,hα.ne']
        rw [hs]
        ring
    _ = _ := by rw [projection_columns_inner _ (cutoffKernel_isSymm n (n-1))
      (cutoffKernel_idempotent n (n-1))]

#print axioms simplexColumn_inner_kernel
end AiMath.Quantum
