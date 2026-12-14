module

public import AiMath.QuantumSOSZero
public import AiMath.QuantumRestrictedSOS
public import AiMath.QuantumQuerySingletonMissingCharacter

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

 theorem sosError_singleton_lower (n q : ℕ) (x₀ : Cube n)
    (hα : retainedFraction n q<1) :
    (1-retainedFraction n q)/
      ((1-retainedFraction n q)+retainedFraction n q*((Fintype.card (Cube n):ℝ)-1))≤
      sosError (LinearMap.range (cutoffMatrix n q).mulVecLin) (fun x=>decide (x=x₀)) := by
  have hh := quantum_sos_compression n q {x₀} (retainedFraction n q)
    (retainedFraction_pos n q).le hα (Finset.singleton_nonempty x₀) (fun v hv=>?_)
  · simpa only [Finset.card_singleton,Nat.cast_one,mul_one,Finset.mem_singleton] using hh
  · rw [singleton_supported_quadratic (cutoffMatrix n q) x₀ v hv]
    have hd : cutoffMatrix n q x₀ x₀=retainedFraction n q := cutoffKernel_diagonal n q x₀
    rw [hd]

 theorem singleton_fraction_one_missing (N : ℝ) (hN : 0<N) :
    (1-(N-1)/N)/((1-(N-1)/N)+(N-1)/N*(N-1))=1/(1+(N-1)^2) := by
  have ha : 1-(N-1)/N=1/N := by field_simp [hN.ne'] <;> ring
  have hd : 1-(N-1)/N+(N-1)/N*(N-1)=(1+(N-1)^2)/N := by
    field_simp [hN.ne'] <;> ring
  rw [hd,ha,div_div_div_cancel_right₀ hN.ne']

/-- The worst-function SOS relaxation is exactly determined at n−1 queries.
The lower bound is the same concrete singleton compression obstruction. -/
theorem quantum_sos_one_missing (n : ℕ) (hn : 0<n) :
    worstSOSError (LinearMap.range (cutoffMatrix n (n-1)).mulVecLin)=
      1/(1+((2:ℝ)^n-1)^2) := by
  let N : ℝ := (2:ℝ)^n
  have hN : 0<N := by dsimp [N]; positivity
  have hα : retainedFraction n (n-1)=(N-1)/N := retainedFraction_one_missing n hn
  have hg : missingFraction n (n-1)=1/N := by
    have hc := retainedFraction_complement n (n-1)
    rw [hα] at hc
    have he : 1-(N-1)/N=1/N := by field_simp [hN.ne'] <;> ring
    linarith
  apply le_antisymm
  · have hb := (quantum_sos_upper n (n-1)).trans (min_le_right _ _)
    rw [hg] at hb
    have he : (1/N)^2/((1/N)^2+(1-1/N)^2)=1/(1+(N-1)^2) := by
      have hd : (1/N)^2+(1-1/N)^2=(1+(N-1)^2)/N^2 := by
        field_simp [hN.ne'] <;> ring
      rw [hd,div_pow,one_pow,div_div_div_cancel_right₀ (pow_ne_zero 2 hN.ne')]
    exact hb.trans_eq he
  · let V := LinearMap.range (cutoffMatrix n (n-1)).mulVecLin
    have hbdd : BddAbove (Set.range (sosError V)) := by
      refine ⟨1,?_⟩
      rintro e ⟨f,rfl⟩
      exact csInf_le (sosFeasibleErrors_bddBelow V f) (quantum_sos_one_feasible n (n-1) f)
    let x₀ : Cube n := fun _ => false
    have hαlt : retainedFraction n (n-1)<1 := by
      rw [hα]
      apply (div_lt_one hN).mpr
      linarith
    have hb := sosError_singleton_lower n (n-1) x₀ hαlt
    rw [hα] at hb
    have hc : (Fintype.card (Cube n):ℝ)=N := by simp [N,Cube]
    rw [hc,singleton_fraction_one_missing N hN] at hb
    exact hb.trans (le_csSup hbdd (Set.mem_range_self _))

#print axioms quantum_sos_one_missing
end AiMath.Quantum
