module

public import AiMath.LittlewoodFixedBinaryRate
public import AiMath.LittlewoodSparseProbability

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The full exponential probability estimate for arbitrary monic integral
competitors. The sparse event is included once, after all fixed-family
nonsparse estimates are summed over the complete binary factor family. -/
theorem integral_competitor_exponential_probability :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ N : ℕ,
      uniformProbability (fun v : Fin N → Bool => HasIntegralCompetitor N (signPolynomial v)) ≤
        C*Real.exp (-c*N) := by
  obtain ⟨σ,cS,CS,hσ,hcS,hCS,hsparse⟩ := sparse_lemma_21
  obtain ⟨p⟩ := exists_uniform_branch_parameters σ hσ
  let c₀ : ℝ := min p.alpha p.delta/32
  have hc₀ : 0<c₀ := div_pos (lt_min p.alpha_pos p.delta_pos) (by norm_num)
  obtain ⟨N₁,hscales⟩ := p.eventually_large_scales
  obtain ⟨N₂,hunion⟩ := eventually_binary_companion_union c₀ hc₀
  let N₀ := max N₁ N₂
  let c : ℝ := min cS (c₀/2)
  have hc : 0<c := lt_min hcS (by positivity)
  have hcleS : c≤cS := min_le_left _ _
  have hcle₀ : c≤c₀/2 := min_le_right _ _
  let C : ℝ := (CS+1)+Real.exp (c*N₀)
  have hC : 0<C := by dsimp [C]; positivity
  have hClarge : CS+1≤C := by dsimp [C]; have he := (Real.exp_pos (c*N₀)).le; linarith
  have hCsmall : Real.exp (c*N₀)≤C := by dsimp [C]; linarith
  refine ⟨c,C,hc,hC,?_⟩
  intro N
  by_cases hN : N₀≤N
  · obtain ⟨_hNpos,hα,hη⟩ := hscales N ((le_max_left _ _).trans hN)
    have hlocal (F : BinaryFactorization (allOnes N)) :
        uniformProbability (fun v : Fin N → Bool => HasFixedBinaryCompanion F v ∧
          ¬HasSparseLargeDivisor N ⌊σ*N⌋₊ (signPolynomial v))≤Real.exp (-c₀*N) := by
      have h := p.fixed_binary_nonsparse_rate N F hα hη
      convert h using 1
      dsimp [c₀]
      congr 1
      ring
    have hbound := hunion N ⌊σ*N⌋₊ ((le_max_right _ _).trans hN) hlocal
    have hSrate : Real.exp (-cS*N)≤Real.exp (-c*N) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hcleS (Nat.cast_nonneg N)
      nlinarith
    have h₀rate : Real.exp (-c₀*N/2)≤Real.exp (-c*N) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hcle₀ (Nat.cast_nonneg N)
      nlinarith
    calc
      _ ≤ uniformProbability (fun v : Fin N → Bool => HasSparseLargeDivisor N ⌊σ*N⌋₊ (signPolynomial v))+
          Real.exp (-c₀*N/2) := hbound
      _ ≤ CS*Real.exp (-cS*N)+Real.exp (-c₀*N/2) := add_le_add (hsparse N) (le_refl _)
      _ ≤ CS*Real.exp (-c*N)+Real.exp (-c*N) :=
        add_le_add (mul_le_mul_of_nonneg_left hSrate hCS.le) h₀rate
      _ = (CS+1)*Real.exp (-c*N) := by ring
      _ ≤ C*Real.exp (-c*N) := mul_le_mul_of_nonneg_right hClarge (Real.exp_pos _).le
  · have hNNat : N≤N₀ := by omega
    have hNreal : (N:ℝ)≤N₀ := by exact_mod_cast hNNat
    have hfinite : (1:ℝ)≤Real.exp (c*N₀)*Real.exp (-c*N) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have h := mul_le_mul_of_nonneg_left hNreal hc.le
      linarith
    exact (uniformProbability_le_one _).trans
      (hfinite.trans (mul_le_mul_of_nonneg_right hCsmall (Real.exp_pos _).le))

/-- Exact counting formulation of manuscript Theorem 1.3, on n independent
sign bits. No bound on competitor coefficients or supplied factorization is
an additional assumption of this theorem. -/
theorem theorem_13 : Theorem13 := by
  obtain ⟨c,C,hc,hC,hbound⟩ := integral_competitor_exponential_probability
  refine ⟨c,C,hc,hC,?_⟩
  intro N
  simpa [uniformProbability,competitorCount] using hbound N

#print axioms theorem_13
end AiMath.Littlewood
