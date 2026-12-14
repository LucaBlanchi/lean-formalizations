module

public import AiMath.QuantumRestrictedProjection
public import AiMath.QuantumQueryErrorCompression
public import AiMath.QuantumUnrestrictedUpper

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

 theorem compression_fraction_ge_product (N a c : ℝ)
    (hN : 0<N) (ha : 0<a) (haN : a≤N) (hc : 0<c) (hc1 : c≤1) :
    c*a/N ≤ c*a/(c*a+(1-c)*(N-a)) := by
  have hnum : 0<c*a := mul_pos hc ha
  have hden : 0<c*a+(1-c)*(N-a) := by
    have := mul_nonneg (by linarith : 0≤1-c) (by linarith : 0≤N-a)
    linarith
  have hca : c*a≤a := by nlinarith
  have hrest : (1-c)*(N-a)≤N-a := by nlinarith
  exact div_le_div_of_nonneg_left hnum.le hden (by linarith)

 theorem cutoff_complement_diagonal (n q : ℕ) (x : Cube n) :
    (1-cutoffMatrix n q) x x=missingFraction n q := by
  have hc : (Fintype.card (RetainedFourier n q):ℝ)=(cutoff n q).card := by simp [RetainedFourier]
  have he := retainedFraction_eq_one_sub_missing n q
  rw [hc] at he
  change (1:Matrix (Cube n) (Cube n) ℝ) x x-cutoffKernel n q x x=_
  rw [Matrix.one_apply_eq,cutoffKernel_diagonal]
  linarith

 theorem supported_cutoff_from_complement (n q : ℕ) (A : Finset (Cube n)) (c : ℝ)
    (hR : ∀v:Cube n→ℝ,(∀x∉A,v x=0)→c*(∑x,(v x)^2)≤v ⬝ᵥ ((1-cutoffMatrix n q)*ᵥv)) :
    ∀v:Cube n→ℝ,(∀x∉A,v x=0)→v ⬝ᵥ (cutoffMatrix n q*ᵥv)≤(1-c)*(v ⬝ᵥv) := by
  intro v hv
  have h:=hR v hv
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub] at h
  have hs : (∑x,(v x)^2)=v ⬝ᵥv := by simp [dotProduct,pow_two]
  rw [hs] at h
  nlinarith

 theorem worstQuantumError_ge_restricted (n q : ℕ) (A : Finset (Cube n)) (c : ℝ)
    (hc : 0<c) (hc1 : c≤1) (hA : A.Nonempty)
    (hR : ∀v:Cube n→ℝ,(∀x∉A,v x=0)→c*(∑x,(v x)^2)≤v ⬝ᵥ ((1-cutoffMatrix n q)*ᵥv)) :
    c*(A.card:ℝ)/(Fintype.card (Cube n):ℝ)≤worstQuantumError n q := by
  have hcomp := quantumError_compression n q A (1-c) (by linarith) (by linarith) hA
    (supported_cutoff_from_complement n q A c hR)
  have hprod := compression_fraction_ge_product (Fintype.card (Cube n)) A.card c
    (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hA.card_pos)
    (by exact_mod_cast Finset.card_le_univ A) hc hc1
  have hsup := le_csSup (worstQuantumError_bddAbove n q)
    (show quantumError n q (fun x => decide (x∈A))∈Set.range (quantumError n q) from ⟨_,rfl⟩)
  apply hprod.trans
  apply le_trans _ hsup
  convert hcomp using 1 <;> ring

#print axioms worstQuantumError_ge_restricted
end AiMath.Quantum
