module

public import AiMath.QuantumAEApproximateCounting

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

/-- Deterministic information supplied by a coarse bias estimate. -/
theorem coarse_parameter_bounds {b bhat E : ℝ} (hE : 0≤E) (hgood : |bhat-b|≤E) :
    E≤|bhat|+E ∧ |b|≤|bhat|+E ∧ |bhat|+E≤|b|+2*E := by
  obtain ⟨hl,hr⟩ := abs_le.mp hgood
  have hleft : |b|≤|bhat|+E := abs_le.mpr ⟨by linarith [neg_abs_le bhat],
    by linarith [le_abs_self bhat]⟩
  have hright : |bhat|≤|b|+E := abs_le.mpr ⟨by linarith [neg_abs_le b],
    by linarith [le_abs_self b]⟩
  exact ⟨by linarith [abs_nonneg bhat],hleft,by linarith⟩

/-- The actual approximate counter supplies a finite-output coarse bias
estimator with a fixed all-input query cap. No asymptotic rounding or walk
budget inequality is assumed here. -/
theorem coarse_bias_readout {n : ℕ} (anchor : Fin n) (t : ℕ) (ht : 1≤t)
    {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) :
    ∃ (X W : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Fintype W)
      (T : ℕ) (B : ReadoutAlgorithm n 2 W X T) (bias : X→ℝ),
      T≤64*t*(Nat.ceil (9*Real.log (1/δ))+1) ∧
      (∀z,|bias z|≤n) ∧
      ∀x:Cube n,
        1-δ≤∑p,if |bias (B.readout p)-((n:ℝ)-2*(∑i:Fin n,if x i then (1:ℝ) else 0))|≤
          2*(n:ℝ)*((1/2:ℝ)/(t:ℝ)+1/(t:ℝ)^2) then
          Complex.normSq ((B.finalState x).ofLp p) else 0 := by
  classical
  obtain ⟨X,W,hX,hD,hW,T,B,est,hcap,hest,hmain⟩ :=
    approximate_counting_readout anchor t ht hδ0 hδ1
  letI : Fintype X := hX
  letI : DecidableEq X := hD
  letI : Fintype W := hW
  refine ⟨X,W,hX,hD,hW,T,B,(fun z=>(n:ℝ)-2*est z),hcap,?_,?_⟩
  · intro z
    apply abs_le.mpr
    obtain ⟨h0,h1⟩ := hest z
    constructor <;> linarith
  · intro x
    have hgood (p : Fin n×ZMod 2×W)
        (hp : |est (B.readout p)-(∑i:Fin n,if x i then (1:ℝ) else 0)|≤
          (n:ℝ)*((1/2:ℝ)/(t:ℝ)+1/(t:ℝ)^2)) :
        |((n:ℝ)-2*est (B.readout p))-((n:ℝ)-2*(∑i:Fin n,if x i then (1:ℝ) else 0))|≤
          2*(n:ℝ)*((1/2:ℝ)/(t:ℝ)+1/(t:ℝ)^2) := by
      have he : ((n:ℝ)-2*est (B.readout p))-((n:ℝ)-2*(∑i:Fin n,if x i then (1:ℝ) else 0))=
          (-2:ℝ)*(est (B.readout p)-(∑i:Fin n,if x i then (1:ℝ) else 0)) := by ring
      rw [he,abs_mul]
      rw [show |(-2:ℝ)|=2 by norm_num]
      nlinarith [hp]
    apply (hmain x).trans
    apply Finset.sum_le_sum
    intro p hp
    by_cases h : |est (B.readout p)-(∑i:Fin n,if x i then (1:ℝ) else 0)|≤
      (n:ℝ)*((1/2:ℝ)/(t:ℝ)+1/(t:ℝ)^2)
    · simp only [h,hgood p h,ite_true]
      exact le_rfl
    · simp only [h,ite_false]
      split_ifs <;> simp [Complex.normSq_nonneg]

#print axioms coarse_parameter_bounds
#print axioms coarse_bias_readout
end AiMath.Quantum
