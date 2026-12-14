module

public import AiMath.QuantumQuerySingleton

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

 theorem cutoff_one_missing (n : ℕ) (hn : 0<n) :
    cutoff n (n-1)=(Finset.univ : Finset (Finset (Fin n))).erase Finset.univ := by
  ext S
  have hlt : S.card<n ↔S≠Finset.univ := by
    simpa using S.card_lt_iff_ne_univ
  have hle : S.card≤n-1 ↔S.card<n := by omega
  simp only [cutoff,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_erase,hle,hlt,and_true]

 theorem retainedFraction_one_missing (n : ℕ) (hn : 0<n) :
    retainedFraction n (n-1)=((2:ℝ)^n-1)/(2:ℝ)^n := by
  unfold retainedFraction
  rw [cutoff_one_missing n hn,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  have hp : 1≤2^n := Nat.one_le_pow n 2 (by omega)
  simp only [Fintype.card_finset,Fintype.card_fin]
  rw [Nat.cast_sub hp]
  simp

/-- The lower half of the one-missing-character proposition, established for
actual physical query algorithms and every singleton target. -/
theorem quantumError_one_missing_singleton_lower (n : ℕ) (hn : 0<n) (x₀ : Cube n) :
    1/(1+((2:ℝ)^n-1)^2)≤quantumError n (n-1) (fun x=>decide (x=x₀)) := by
  have hN : 0<(2:ℝ)^n := by positivity
  have hα : retainedFraction n (n-1)<1 := by
    rw [retainedFraction_one_missing n hn]
    apply (div_lt_one hN).mpr
    linarith
  have hh := quantumError_singleton_lower n (n-1) x₀ hα
  rw [retainedFraction_one_missing n hn] at hh
  have hc : (Fintype.card (Cube n):ℝ)=(2:ℝ)^n := by simp [Cube]
  rw [hc] at hh
  have he :
      (1-((2:ℝ)^n-1)/(2:ℝ)^n)/
        ((1-((2:ℝ)^n-1)/(2:ℝ)^n)+((2:ℝ)^n-1)/(2:ℝ)^n*((2:ℝ)^n-1))
        =1/(1+((2:ℝ)^n-1)^2) := by
    have hnum : 1-((2:ℝ)^n-1)/(2:ℝ)^n=1/(2:ℝ)^n := by
      field_simp [hN.ne']
      <;> ring
    have hden : 1-((2:ℝ)^n-1)/(2:ℝ)^n+
        ((2:ℝ)^n-1)/(2:ℝ)^n*((2:ℝ)^n-1)=
          (1+((2:ℝ)^n-1)^2)/(2:ℝ)^n := by
      field_simp [hN.ne']
      <;> ring
    rw [hden,hnum,div_div_div_cancel_right₀ hN.ne']
  rwa [he] at hh

#print axioms quantumError_one_missing_singleton_lower
end AiMath.Quantum
