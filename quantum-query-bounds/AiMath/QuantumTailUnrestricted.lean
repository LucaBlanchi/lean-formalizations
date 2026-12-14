module

public import AiMath.QuantumTailLargeThresholds
public import AiMath.QuantumRestrictedTail
public import AiMath.QuantumUnrestrictedUpper

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

/-- The at-most-query convention gives genuine inclusion of physical circuits. -/
theorem quantumFeasibleErrors_mono {n q r : ℕ} (hqr : q≤r) (f : Cube n → Bool) :
    quantumFeasibleErrors n q f⊆quantumFeasibleErrors n r f := by
  rintro ε ⟨he,m,k,hm,hk,ψ,hψ,G,herr⟩
  exact ⟨he,m,k,hm,hk.trans hqr,ψ,hψ,G,herr⟩

theorem quantumError_antitone (n : ℕ) (f : Cube n → Bool) :
    Antitone (fun q => quantumError n q f) := by
  intro q r hqr
  apply le_csInf (quantumFeasibleErrors_nonempty n q f)
  intro ε hε
  exact csInf_le (quantumFeasibleErrors_bddBelow n r f) (quantumFeasibleErrors_mono hqr f hε)

theorem worstQuantumError_antitone (n : ℕ) : Antitone (worstQuantumError n) := by
  intro q r hqr
  unfold worstQuantumError
  apply csSup_le (show (Set.range (quantumError n r)).Nonempty from ⟨_,⟨fun _ => false,rfl⟩⟩)
  rintro ε ⟨f,rfl⟩
  exact (quantumError_antitone n f hqr).trans
    (le_csSup (worstQuantumError_bddAbove n q) ⟨f,rfl⟩)

theorem profileThreshold_eq_quantumThreshold (n : ℕ) (ε : ℝ) :
    errorProfileThreshold worstQuantumError n ε=quantumThreshold n ε := rfl

/-- The upper moderate-deviation budget bracket for the literal physical
unrestricted optimum. No error-envelope premise remains. -/
theorem quantumThreshold_moderate_upper (L : ℕ → ℝ) {t : ℝ} (ht : 0<t)
    (hL : Tendsto L atTop atTop) (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0))
    (htp : 1<2*t^2) :
    ∀ᶠ n in atTop, quantumThreshold n (Real.exp (-L n))≤moderateBudget t L n := by
  have hE : ∀ᶠ n in atTop, worstQuantumError n (moderateBudget t L n)≤
      (1:ℝ)*(binomialTail n (moderateBudget t L n))^1 := by
    exact Eventually.of_forall (fun n => by simpa using worstQuantumError_le_binomialTail n (moderateBudget t L n))
  have h := errorProfileThreshold_moderate_upper worstQuantumError L ht (by norm_num : (0:ℝ)<1) 1
    hL hL0 hE (by simpa using htp)
  simpa only [profileThreshold_eq_quantumThreshold] using h

/-- The lower moderate-deviation budget bracket, using the proved γ²/32
physical-query lower bound and actual circuit monotonicity. -/
theorem quantumThreshold_moderate_lower (L : ℕ → ℝ) {t : ℝ} (ht : 0<t)
    (hL : Tendsto L atTop atTop) (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0))
    (htp : 4*t^2<1) :
    ∀ᶠ n in atTop, moderateBudget t L n<quantumThreshold n (Real.exp (-L n)) := by
  have hE : ∀ᶠ n in atTop, (1/32:ℝ)*(binomialTail n (moderateBudget t L n))^2≤
      worstQuantumError n (moderateBudget t L n) := by
    exact Eventually.of_forall (fun n => by
      simpa only [div_eq_mul_inv,mul_comm,one_mul] using worstQuantumError_ge_binomialTail_sq n (moderateBudget t L n))
  have h := errorProfileThreshold_moderate_lower worstQuantumError L ht (by norm_num : (0:ℝ)<1/32) 2
    hL hL0 worstQuantumError_antitone (fun n => (worstQuantumError_full n).le) hE (by norm_num at ⊢; nlinarith)
  simpa only [profileThreshold_eq_quantumThreshold] using h

theorem quantumThreshold_linear_upper (L : ℕ → ℝ) {s a : ℝ}
    (hs : 1/2<s) (hs1 : s<1)
    (hL : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 a)) (hsI : a<binomialRate s) :
    ∀ᶠ n : ℕ in atTop, quantumThreshold n (Real.exp (-L n))≤⌊s*(n:ℝ)⌋₊ := by
  have hE : ∀ᶠ n : ℕ in atTop, worstQuantumError n ⌊s*(n:ℝ)⌋₊≤
      (1:ℝ)*(binomialTail n ⌊s*(n:ℝ)⌋₊)^1 := by
    exact Eventually.of_forall (fun n => by simpa using worstQuantumError_le_binomialTail n ⌊s*(n:ℝ)⌋₊)
  have h := errorProfileThreshold_linear_upper worstQuantumError L hs hs1 (by norm_num : (0:ℝ)<1) 1
    hL hE (by simpa using hsI)
  simpa only [profileThreshold_eq_quantumThreshold] using h

theorem quantumThreshold_linear_lower (L : ℕ → ℝ) {s a : ℝ}
    (hs : 1/2<s) (hs1 : s<1)
    (hL : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 a)) (hsI : 2*binomialRate s<a) :
    ∀ᶠ n : ℕ in atTop, ⌊s*(n:ℝ)⌋₊<quantumThreshold n (Real.exp (-L n)) := by
  have hE : ∀ᶠ n : ℕ in atTop, (1/32:ℝ)*(binomialTail n ⌊s*(n:ℝ)⌋₊)^2≤
      worstQuantumError n ⌊s*(n:ℝ)⌋₊ := by
    exact Eventually.of_forall (fun n => by
      simpa only [div_eq_mul_inv,mul_comm,one_mul] using worstQuantumError_ge_binomialTail_sq n ⌊s*(n:ℝ)⌋₊)
  have h := errorProfileThreshold_linear_lower worstQuantumError L hs hs1 (by norm_num : (0:ℝ)<1/32) 2
    hL worstQuantumError_antitone (fun n => (worstQuantumError_full n).le) hE (by norm_num at ⊢; linarith)
  simpa only [profileThreshold_eq_quantumThreshold] using h

#print axioms worstQuantumError_antitone
#print axioms quantumThreshold_moderate_lower
#print axioms quantumThreshold_linear_lower
end AiMath.Quantum
