module

public import AiMath.QuantumQuerySimplexProjectionEffect
public import AiMath.QuantumQuerySingletonMissingCharacter

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

/-- The explicit simplex measurement is also an actual unrestricted query
algorithm. No exact-query classification is used here. -/
theorem quantumError_simplex_upper (n : ℕ) (hn : 0<n) (A : Finset (Cube n))
    (hA : A.Nonempty) (hB : Aᶜ.Nonempty) :
    quantumError n (n-1) (fun x=>decide (x∈A))≤
      (A.card:ℝ)*(Aᶜ.card:ℝ)/
        ((((2:ℝ)^n)-1)*((A.card:ℝ)^2+(Aᶜ.card:ℝ)^2)) := by
  obtain ⟨E,hE,hEc,hprob⟩:=simplex_projection_effect n hn A hA hB
  have hN : 1<(2:ℝ)^n := by exact_mod_cast Nat.one_lt_pow hn.ne' (by omega : 1<2)
  have he : 0≤(A.card:ℝ)*(Aᶜ.card:ℝ)/
      ((((2:ℝ)^n)-1)*((A.card:ℝ)^2+(Aᶜ.card:ℝ)^2)) := by positivity
  apply quantumError_le_projection_measurement n (n-1) _ E hE hEc _ he
  intro x
  have hh:=hprob x
  simpa only [decide_eq_true_eq] using hh.le

/-- Exact error of a singleton at the one-missing-character budget. Both
inequalities concern actual physical circuits and the concrete optimum. -/
theorem quantumError_one_missing_singleton_exact (n : ℕ) (hn : 0<n) (x₀ : Cube n) :
    quantumError n (n-1) (fun x=>decide (x=x₀))=1/(1+((2:ℝ)^n-1)^2) := by
  have hcard : ({x₀}ᶜ:Finset (Cube n)).card=2^n-1 := by
    rw [Finset.card_compl,Finset.card_singleton]
    simp [Cube]
  have hpow : 1<2^n := Nat.one_lt_pow hn.ne' (by omega : 1<2)
  have hcomp : ({x₀}ᶜ:Finset (Cube n)).Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  have hu:=quantumError_simplex_upper n hn {x₀} (by simp) hcomp
  have hNat : 1≤2^n := by omega
  simp only [Finset.mem_singleton,Finset.card_singleton,Nat.cast_one,hcard,
    Nat.cast_sub hNat,Nat.cast_pow,Nat.cast_ofNat,mul_one,one_mul,one_pow] at hu
  have hN : (2:ℝ)^n-1≠0 := by exact_mod_cast (show 2^n-1≠0 by omega)
  have herr : ((2:ℝ)^n-1)/(((2:ℝ)^n-1)*(1+((2:ℝ)^n-1)^2))=
      1/(1+((2:ℝ)^n-1)^2) := by
    field_simp [hN]
  rw [herr] at hu
  exact le_antisymm hu (quantumError_one_missing_singleton_lower n hn x₀)

#print axioms quantumError_one_missing_singleton_exact
end AiMath.Quantum
