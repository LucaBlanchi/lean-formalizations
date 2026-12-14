module

public import AiMath.QuantumCube

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

/-- Coefficient extraction as a genuine real linear functional. -/
noncomputable def fourierLinear {n : ℕ} (S : Finset (Fin n)) :
    (Cube n → ℝ) →ₗ[ℝ] ℝ where
  toFun f := fourier f S
  map_add' f g := by simp [fourier,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' c f := by simp [fourier,Finset.mul_sum,mul_assoc,mul_left_comm]

 theorem walsh_linearIndependent (n : ℕ) :
    LinearIndependent ℝ (fun S : Finset (Fin n) => walsh S) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg S
  have hh := congrArg (fourierLinear S) hg
  simp only [map_sum,map_smul,map_zero] at hh
  simpa [fourierLinear,fourier_walsh] using hh

/-- The low-degree character family has the expected exact dimension. -/
theorem cutoff_span_finrank (n q : ℕ) :
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range (fun S : {S : Finset (Fin n) // S.card ≤ q} => walsh S.1))) =
      Fintype.card {S : Finset (Fin n) // S.card ≤ q} := by
  exact finrank_span_eq_card ((walsh_linearIndependent n).comp
    (fun S : {S : Finset (Fin n) // S.card ≤ q} => S.1) Subtype.val_injective)

#print axioms walsh_linearIndependent
#print axioms cutoff_span_finrank
end AiMath.Quantum
