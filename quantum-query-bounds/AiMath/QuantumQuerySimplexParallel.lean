module

public import AiMath.QuantumQuerySimplexProjectionEffect
public import AiMath.QuantumQueryParallelProjectionMeasurement

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

/-- The simplex measurement gives an actual parallel q=n−1 bit-query
algorithm for every nonconstant class partition, with the printed error. -/
theorem parallelError_simplex_upper (n : ℕ) (hn : 0<n) (A : Finset (Cube n))
    (hA : A.Nonempty) (hB : Aᶜ.Nonempty) :
    parallelError n (n-1) (fun x=>decide (x∈A))≤
      (A.card:ℝ)*(Aᶜ.card:ℝ)/
        ((((2:ℝ)^n)-1)*((A.card:ℝ)^2+(Aᶜ.card:ℝ)^2)) := by
  obtain ⟨E,hE,hEc,hprob⟩:=simplex_projection_effect n hn A hA hB
  have hN : 1<(2:ℝ)^n := by exact_mod_cast Nat.one_lt_pow hn.ne' (by omega : 1<2)
  have he : 0≤(A.card:ℝ)*(Aᶜ.card:ℝ)/
      ((((2:ℝ)^n)-1)*((A.card:ℝ)^2+(Aᶜ.card:ℝ)^2)) := by positivity
  apply parallelError_le_projection_measurement n (n-1) _ E hE hEc _ he
  intro x
  have hh:=hprob x
  simpa only [decide_eq_true_eq] using hh.le

#print axioms parallelError_simplex_upper
end AiMath.Quantum
