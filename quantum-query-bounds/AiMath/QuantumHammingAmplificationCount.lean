module

public import AiMath.QuantumHammingMatchedAmplitude
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- The matched-phase conditions are inhabited by a fixed odd query count
for every admissible transition lower bound c. The count depends on c only. -/
theorem exists_matched_odd_amplification {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    ∃ m : ℕ,
      let N : ℝ := 2*(m:ℝ)+1
      let θ := Real.pi/(2*N)
      0<N ∧ 0<Real.sin θ ∧ Real.sin θ≤c/2 ∧
        N*Real.arcsin (Real.sin θ)=Real.pi/2 ∧ N*Real.sin θ≤Real.pi/2 := by
  let m : ℕ := ⌈Real.pi/c⌉₊
  let N : ℝ := 2*(m:ℝ)+1
  let θ := Real.pi/(2*N)
  have hN : 0<N := by dsimp [N]; positivity
  have hm : Real.pi/c≤(m:ℝ) := Nat.le_ceil _
  have hNge : Real.pi/c≤N := by
    have hm0 : (0:ℝ)≤(m:ℝ):=Nat.cast_nonneg m
    dsimp [N]
    linarith
  have hNc : Real.pi≤N*c := (div_le_iff₀ hc).1 hNge
  have hθ : 0<θ := by dsimp [θ]; exact div_pos Real.pi_pos (by positivity)
  have hθc : θ≤c/2 := by
    dsimp [θ]
    apply (div_le_iff₀ (show 0<2*N by positivity)).2
    nlinarith
  have hθpi : θ<Real.pi/2 := by linarith [Real.pi_gt_three]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hcenter : N*Real.arcsin (Real.sin θ)=Real.pi/2 := by
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) hθpi.le]
    dsimp [θ]
    field_simp [hN.ne'] <;> ring
  refine ⟨m,hN,hsin,le_trans (Real.sin_le hθ.le) hθc,hcenter,?_⟩
  calc
    _ ≤ N*θ := mul_le_mul_of_nonneg_left (Real.sin_le hθ.le) hN.le
    _ = _ := by dsimp [θ]; field_simp [hN.ne'] <;> ring

#print axioms exists_matched_odd_amplification
end
end AiMath.Quantum.Hamming
