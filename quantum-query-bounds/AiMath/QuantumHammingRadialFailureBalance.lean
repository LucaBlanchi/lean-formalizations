module

public import AiMath.QuantumHammingRadialScalar

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Exact failure-port balance for the actual weighted layer amplitude.
No division estimate is assumed; this is the weighted residual-bias identity
with the known layer and residual normalizations. -/
theorem radial_failure_balance (n j : ℕ) (x : Cube n) (M : Matching n)
    (hM : M.val.card=j) :
    (matchingLayerFullState n j x).ofLp M*
      ((((∑i : Fin (residualCount M),bitSign (x (residualRoute M i)))/
        (residualCount M:ℝ)):ℝ):ℂ)=
      (radialMu n j x:ℂ)*(matchingLayerFullState n j x).ofLp M := by
  have hcount : residualCount M=n-2*j:=residualCount_layer (⟨M,hM⟩ : Layer n j)
  have hcountR : (residualCount M:ℝ)=((n-2*j:ℕ):ℝ):=by exact_mod_cast hcount
  have hb:=weighted_routed_bias x M
  have he : (hWeight x M/Real.sqrt (Lambda n j x))*
      ((∑i : Fin (residualCount M),bitSign (x (residualRoute M i)))/((n-2*j:ℕ):ℝ))=
      radialMu n j x*(hWeight x M/Real.sqrt (Lambda n j x)) := by
    change (hWeight x M/Real.sqrt (Lambda n j x))*
      ((∑i : Fin (residualCount M),sign x (residualRoute M i))/((n-2*j:ℕ):ℝ))=_
    simp only [radialMu,radialBias,div_eq_mul_inv]
    calc
      _ = (hWeight x M*(∑i : Fin (residualCount M),sign x (residualRoute M i)))*
          ((((n-2*j:ℕ):ℝ))⁻¹*(Real.sqrt (Lambda n j x))⁻¹) := by ring
      _ = ((((colorSet x false).card:ℝ)-((colorSet x true).card:ℝ))*hWeight x M)*
          ((((n-2*j:ℕ):ℝ))⁻¹*(Real.sqrt (Lambda n j x))⁻¹) := by rw [hb]
      _ = _ := by ring
  rw [matchingLayerFullState_apply,if_pos hM,hcountR]
  have hh:=congrArg Complex.ofReal he
  push_cast at hh
  convert hh using 1 <;> push_cast <;> ring

#print axioms radial_failure_balance
end AiMath.Quantum.Hamming
