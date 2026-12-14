module

public import AiMath.QuantumRestrictedError

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

 theorem floor_ge_half {x : ℝ} (hx : 1≤x) : x/2≤(⌊x⌋₊:ℝ) := by
  have h1 : 1≤⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have h1r : (1:ℝ)≤(⌊x⌋₊:ℝ) := by exact_mod_cast h1
  have hf := Nat.lt_floor_add_one x
  linarith

/-- The manuscript's unrestricted finite tail lower bound, for the literal
optimal error over physical bit-query circuits and arbitrary ancillas. -/
theorem worstQuantumError_ge_missingFraction_sq (n q : ℕ) :
    (missingFraction n q)^2/32≤worstQuantumError n q := by
  let γ := missingFraction n q
  let N : ℝ := Fintype.card (Cube n)
  have hN : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hγ0 : 0≤γ := missingFraction_nonneg n q
  have hγ1 : γ<1 := missingFraction_lt_one n q
  by_cases hz : γ=0
  · change γ^2/32≤worstQuantumError n q
    rw [hz]
    simpa using worstQuantumError_nonneg n q
  have hγ : 0<γ := lt_of_le_of_ne hγ0 (Ne.symm hz)
  let R : Matrix (Cube n) (Cube n) ℝ := 1-cutoffMatrix n q
  have hRt : R.transpose=R := by
    have ht : (cutoffMatrix n q).transpose=cutoffMatrix n q := cutoffKernel_isSymm n q
    simp [R,ht]
  have hR : R*R=R := by
    dsimp [R]
    calc
      _ = 1-cutoffMatrix n q-cutoffMatrix n q+cutoffMatrix n q*cutoffMatrix n q := by noncomm_ring
      _ = _ := by rw [cutoffKernel_idempotent]; abel
  have hdiag : ∀j,R j j=γ := cutoff_complement_diagonal n q
  by_cases hr : 4≤N*γ
  · obtain ⟨A,hcard,hprincipal⟩ := restricted_projection_principal
      (show 1≤Fintype.card (Cube n) by exact Fintype.card_pos) R hRt hR hγ hdiag
    have hcardr : N*γ/8≤(A.card:ℝ) := by
      have hf := floor_ge_half (show 1≤N*γ/4 by linarith)
      have hc : (⌊N*γ/4⌋₊:ℝ)≤(A.card:ℝ) := by exact_mod_cast hcard
      linarith
    have hA : A.Nonempty := Finset.card_pos.mp (by
      have hcpos : (0:ℝ)<A.card := lt_of_lt_of_le (by positivity) hcardr
      exact_mod_cast hcpos)
    have he := worstQuantumError_ge_restricted n q A (γ/4) (by positivity) (by linarith) hA hprincipal
    have hnum := mul_le_mul_of_nonneg_left hcardr (show 0≤γ/4 by positivity)
    have hl : γ^2/32≤(γ/4)*(A.card:ℝ)/N := by
      apply (le_div_iff₀ hN).mpr
      nlinarith
    exact hl.trans he
  · push Not at hr
    let x : Cube n := fun _ => false
    have hs : ∀v:Cube n→ℝ,(∀y∉({x}:Finset (Cube n)),v y=0)→
        γ*(∑y,(v y)^2)≤v ⬝ᵥ (R*ᵥv) := by
      intro v hv
      have hsum (f : Cube n→ℝ) : ∑y,v y*f y=v x*f x := by
        apply Finset.sum_eq_single x
        · intro y _ hy
          rw [hv y (by simpa using hy)]
          simp
        · simp
      have hquad : (∑y,(v y)^2)=(v x)^2 := by
        simpa [pow_two] using hsum v
      have hRv : (R*ᵥv) x=R x x*v x := by
        change (∑y,R x y*v y)=R x x*v x
        simpa [mul_comm] using hsum (fun y => R x y)
      change γ*(∑y,(v y)^2)≤∑y,v y*(R*ᵥv) y
      rw [hquad,hsum,hRv,hdiag x]
      nlinarith
    have he := worstQuantumError_ge_restricted n q {x} γ hγ hγ1.le (by simp) hs
    simp only [Finset.card_singleton,Nat.cast_one,mul_one] at he
    have hl : γ^2/32≤γ/N := by
      apply (le_div_iff₀ hN).mpr
      nlinarith [mul_pos hγ hγ]
    exact hl.trans he

 theorem worstQuantumError_ge_binomialTail_sq (n q : ℕ) :
    (binomialTail n q)^2/32≤worstQuantumError n q := by
  rw [← missingFraction_eq_binomialTail]
  exact worstQuantumError_ge_missingFraction_sq n q

#print axioms worstQuantumError_ge_binomialTail_sq
end AiMath.Quantum
