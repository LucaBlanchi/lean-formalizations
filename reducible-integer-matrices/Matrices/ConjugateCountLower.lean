module

public import Matrices.ConjugateCount

@[expose] public section


namespace Matrices
open scoped ENNReal

theorem conjugateCount_ge_one {ι K : Type*} [Fintype ι] [DecidableEq ι]
    (M : K → Matrix ι ι ℝ) (L : ℝ) (h : Matrix ι ι ℝ) (k : K)
    (hk : frob (h*M k*h⁻¹) ≤ L) : 1 ≤ conjugateCount M L h := by
  have he : {X : Matrix ι ι ℝ | frob X ≤ L}.indicator (fun _ => (1 : ℝ≥0∞))
      (h*M k*h⁻¹) = 1 := Set.indicator_of_mem (show h*M k*h⁻¹ ∈ {X | frob X ≤ L} from hk) _
  calc
    1 = _ := he.symm
    _ ≤ conjugateCount M L h := ENNReal.le_tsum (f := fun j =>
      {X : Matrix ι ι ℝ | frob X ≤ L}.indicator (fun _ => (1 : ℝ≥0∞)) (h*M j*h⁻¹)) k
end Matrices
