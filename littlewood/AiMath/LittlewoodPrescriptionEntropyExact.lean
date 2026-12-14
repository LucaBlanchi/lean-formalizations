module

public import AiMath.LittlewoodSinglePrescriptions
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace AiMath.Littlewood
open Filter
open scoped Classical Topology

/-- Literal o(1) form of (2.6). The correction is explicitly log(1/(1-eta))/n,
and its convergence to zero is proved, not assumed. -/
theorem prescription_entropy_26 {η : ℝ} (hη : 0<η) (hhalf : η<1/2) :
    ∃ r : ℕ → ℝ,Tendsto r atTop (𝓝 0) ∧ ∀ n : ℕ,1≤n →
      coloredBinomialPartialSum (n+1) (Nat.floor (η*(n:ℝ))) 8≤
        Real.exp ((n:ℝ)*(Real.binEntropy η+η*Real.log 8+r n)) := by
  let K := 1/(1-η)
  have hK : 0<K := by
    dsimp [K]
    have : 0<1-η := by linarith
    positivity
  refine ⟨fun n => Real.log K/(n:ℝ),?_,?_⟩
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  · intro n hn
    have hnR : (1:ℝ)≤n := by exact_mod_cast hn
    have hn0 : (n:ℝ)≠0 := by linarith
    have hid : (n:ℝ)*(Real.binEntropy η+η*Real.log 8+Real.log K/(n:ℝ))=
        Real.log K+(n:ℝ)*(Real.binEntropy η+η*Real.log 8) := by field_simp <;> ring
    rw [hid,Real.exp_add,Real.exp_log hK]
    exact single_prescription_entropy_bound hη hhalf n

/-- The same o(1) estimate for the actual finite family of prescriptions. -/
theorem singlePrescription_entropy_26 {η : ℝ} (hη : 0<η) (hhalf : η<1/2) :
    ∃ r : ℕ → ℝ,Tendsto r atTop (𝓝 0) ∧ ∀ n : ℕ,1≤n →
      (Nat.card (SinglePrescription (n+1) (Nat.floor (η*(n:ℝ))) 8):ℝ)≤
        Real.exp ((n:ℝ)*(Real.binEntropy η+η*Real.log 8+r n)) := by
  obtain ⟨r,hr,hbound⟩ := prescription_entropy_26 hη hhalf
  refine ⟨r,hr,?_⟩
  intro n hn
  rw [singlePrescription_count]
  exact hbound n hn

#print axioms singlePrescription_entropy_26
end AiMath.Littlewood
