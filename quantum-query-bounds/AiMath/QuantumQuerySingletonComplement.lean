module

public import AiMath.QuantumQuerySimplexUnrestricted
public import AiMath.QuantumQueryErrorComplement
public import AiMath.QuantumUnrestrictedUpper

@[expose] public section
namespace AiMath.Quantum

 theorem quantumError_one_missing_cosingleton_exact (n : ℕ) (hn : 0<n) (x₀ : Cube n) :
    quantumError n (n-1) (fun x=>decide (x≠x₀))=1/(1+((2:ℝ)^n-1)^2) := by
  have hf : (fun x:Cube n=>decide (x≠x₀))=(fun x=>!decide (x=x₀)) := by
    funext x
    simp
  rw [hf,quantumError_complement]
  exact quantumError_one_missing_singleton_exact n hn x₀

 theorem worstQuantumError_one_missing_singleton_lower (n : ℕ) (hn : 0<n) :
    1/(1+((2:ℝ)^n-1)^2)≤worstQuantumError n (n-1) := by
  let x₀ : Cube n:=fun _=>false
  have he:=le_csSup (worstQuantumError_bddAbove n (n-1))
    (show quantumError n (n-1) (fun x=>decide (x=x₀))∈Set.range (quantumError n (n-1))
      from ⟨_,rfl⟩)
  rw [quantumError_one_missing_singleton_exact n hn x₀] at he
  exact he

#print axioms quantumError_one_missing_cosingleton_exact
end AiMath.Quantum
