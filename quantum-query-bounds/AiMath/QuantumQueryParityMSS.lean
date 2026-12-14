module

public import AiMath.QuantumQueryParityCompressionRatio
public import AiMath.QuantumMSSFrame
public import AiMath.QuantumUnrestrictedUpper

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def parityPartitionBound (n q : ℕ) : ℝ :=
  (1/Real.sqrt 2+Real.sqrt (2*retainedFraction n q-1))^2

/-- The frame-partition theorem is applied to the explicit complementary
Walsh-character frame, rather than to an assumed spectral factorization. -/
theorem worstQuantumError_parity_lower (n q : ℕ) (hn : 0<n) (hq : n/2≤q)
    (hη : parityPartitionBound n q<1) :
    (1-parityPartitionBound n q)/(4+2*parityPartitionBound n q)≤
      worstQuantumError n q := by
  let i : Fin n := ⟨0,hn⟩
  let U := parityFrame n q i
  let θ := 2*retainedFraction n q-1
  have hθ : 0≤θ := by
    let x : EvenCube n := ⟨fun _=>false,by simp [walsh,bitSign]⟩
    change 0≤2*retainedFraction n q-1
    rw [←parityFrame_row_square_sum n q i hq x]
    exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  obtain ⟨A,hsize,hbound⟩ := mss_frame_large_subset U θ hθ
    (parityFrame_orthonormal n q i)
    (fun x=>(parityFrame_row_square_sum n q i hq x).le)
  have hsize' : (Fintype.card (Cube n):ℝ)/4≤A.card := by
    rw [evenCube_real_card n hn] at hsize
    have hc : (Fintype.card (Cube n):ℝ)=(2:ℝ)^n := by simp [Cube]
    rw [hc]
    linarith
  have hbound' : ∀v : EvenCube n → ℝ,(∀x,x∉A→v x=0)→
      v ⬝ᵥ(parityDoubleProjection n q*ᵥv)≤parityPartitionBound n q*(v ⬝ᵥv) := by
    intro v hv
    have hh := hbound v hv
    rw [parityFrame_factor_matrix] at hh
    exact hh
  have hl := quantumError_parity_quarter n q hq A hsize' (parityPartitionBound n q)
    (sq_nonneg _) hη hbound'
  exact hl.trans (le_csSup (worstQuantumError_bddAbove n q)
    (show quantumError n q (fun x=>decide (x∈paritySubset A))∈
      Set.range (quantumError n q) from ⟨_,rfl⟩))

#print axioms worstQuantumError_parity_lower
end AiMath.Quantum
