module

public import AiMath.QuantumQueryParityCompression

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

 theorem compression_ratio_lower (a N β : ℝ) (hN : 0<N) (haN : a≤N)
    (hsize : N/4≤a) (hβ : 0≤β) (hβ1 : β<1) :
    (1-β)/(1+2*β)≤(1-β)*a/((1-β)*a+β*(N-a)) := by
  have ha : 0<a := by linarith
  have hd : 0<(1-β)*a+β*(N-a) := by
    have hfirst := mul_pos (sub_pos.mpr hβ1) ha
    have hsecond := mul_nonneg hβ (sub_nonneg.mpr haN)
    linarith
  apply (div_le_div_iff₀ (by linarith : 0<1+2*β) hd).2
  have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ1.le) hβ)
    (show 0≤4*a-N by linarith)
  nlinarith

/-- A quarter-cube parity patch gives the dimension-free error obstruction
used before taking the central-limit limit. -/
theorem quantumError_parity_quarter (n q : ℕ) (hq : n/2≤q)
    (A : Finset (EvenCube n))
    (hsize : (Fintype.card (Cube n):ℝ)/4≤A.card) (η : ℝ)
    (hη : 0≤η) (hη1 : η<1)
    (hframe : ∀v : EvenCube n → ℝ,(∀x,x∉A→v x=0) →
      v ⬝ᵥ (parityDoubleProjection n q*ᵥv)≤η*(v ⬝ᵥv)) :
    (1-η)/(4+2*η)≤quantumError n q (fun x =>decide (x∈paritySubset A)) := by
  have hN : 0<(Fintype.card (Cube n):ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hA : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he,Finset.card_empty,Nat.cast_zero] at hsize
    linarith
  have haN : (A.card:ℝ)≤Fintype.card (Cube n) := by
    rw [← paritySubset_card A]
    exact_mod_cast Finset.card_le_univ (paritySubset A)
  have hh := compression_ratio_lower (A.card:ℝ) (Fintype.card (Cube n):ℝ)
    ((1+η)/2) hN haN hsize (by linarith) (by linarith)
  have hratio : (1-((1+η)/2))/(1+2*((1+η)/2))=(1-η)/(4+2*η) := by
    have hp : 0<2+η := by linarith
    field_simp
    <;> ring
  rw [hratio] at hh
  exact hh.trans (quantumError_parity_compression n q hq A hA η hη hη1 hframe)

#print axioms quantumError_parity_quarter
end AiMath.Quantum
