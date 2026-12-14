module

public import AiMath.QuantumTailUniformLarge

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

theorem quantumThreshold_error_antitone (n : ℕ) {ε δ : ℝ} (hε : 0≤ε) (hεδ : ε≤δ) :
    quantumThreshold n δ≤quantumThreshold n ε := by
  have hne : {q : ℕ | worstQuantumError n q≤ε}.Nonempty :=
    ⟨n,(worstQuantumError_full n).le.trans hε⟩
  exact Nat.sInf_le ((Nat.sInf_mem hne).trans hεδ)

/-- The only remaining bounded-error input needed to make Main1 uniform
is the actual fixed-error parity threshold lower bound. All growing-error
ranges and the saturation in min(n,√(nL)) have already been checked. -/
theorem quantumThreshold_uniform_of_fixed_lower {ε₀ c : ℝ} (hc : 0<c)
    (hfixed : ∀ᶠ n : ℕ in atTop,
      (n:ℝ)/2+c*Real.sqrt (n:ℝ)≤(quantumThreshold n ε₀:ℝ)) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop, ∀ L : ℝ, 1≤L → Real.exp (-L)≤ε₀ →
      (n:ℝ)/2+a*min (n:ℝ) (Real.sqrt ((n:ℝ)*L))≤
          (quantumThreshold n (Real.exp (-L)):ℝ) ∧
      (quantumThreshold n (Real.exp (-L)):ℝ)≤
        (n:ℝ)/2+2*min (n:ℝ) (Real.sqrt ((n:ℝ)*L)) := by
  let a := min (1/64:ℝ) (c/32)
  have ha : 0<a := lt_min (by norm_num) (by positivity)
  refine ⟨a,ha,?_⟩
  filter_upwards [hfixed,eventually_ge_atTop (256:ℕ)] with n hnfixed hn
  intro L hL hε
  have hnR : (0:ℝ)≤n := Nat.cast_nonneg _
  refine ⟨?_,quantumThreshold_uniform_upper (by omega) hL⟩
  by_cases hlarge : 512≤L
  · have hm : 0≤min (n:ℝ) (Real.sqrt ((n:ℝ)*L)) := le_min hnR (Real.sqrt_nonneg _)
    have he := mul_le_mul_of_nonneg_right (min_le_left (1/64:ℝ) (c/32)) hm
    exact (by linarith : (n:ℝ)/2+a*min (n:ℝ) (Real.sqrt ((n:ℝ)*L))≤
      (n:ℝ)/2+(1/64:ℝ)*min (n:ℝ) (Real.sqrt ((n:ℝ)*L))).trans
      (quantumThreshold_uniform_large_lower hn hlarge)
  · have hLhi : L≤512 := le_of_lt (lt_of_not_ge hlarge)
    have hs : Real.sqrt ((n:ℝ)*L)≤32*Real.sqrt (n:ℝ) := by
      have hs0 := Real.sqrt_nonneg ((n:ℝ)*L)
      have hn0 := Real.sqrt_nonneg (n:ℝ)
      have hs2 := Real.sq_sqrt (mul_nonneg hnR (by linarith : 0≤L))
      have hn2 := Real.sq_sqrt hnR
      nlinarith [mul_nonneg hnR (show 0≤512-L by linarith)]
    have hm : min (n:ℝ) (Real.sqrt ((n:ℝ)*L))≤32*Real.sqrt (n:ℝ) :=
      (min_le_right _ _).trans hs
    have he := mul_le_mul_of_nonneg_left hm ha.le
    have hac : a*32≤c := by
      have := min_le_right (1/64:ℝ) (c/32)
      dsimp [a]
      linarith
    have hec := mul_le_mul_of_nonneg_right hac (Real.sqrt_nonneg (n:ℝ))
    have hM := quantumThreshold_error_antitone n (Real.exp_pos (-L)).le hε
    have hMR : (quantumThreshold n ε₀:ℝ)≤(quantumThreshold n (Real.exp (-L)):ℝ) := by
      exact_mod_cast hM
    nlinarith

/-- The uniform statement in the manuscript's ε notation, after supplying
only the actual fixed-error parity lower bound. -/
theorem quantumThreshold_uniform_epsilon_of_fixed_lower {ε₀ c : ℝ} (hc : 0<c)
    (hε₀ : ε₀≤Real.exp (-1))
    (hfixed : ∀ᶠ n : ℕ in atTop,
      (n:ℝ)/2+c*Real.sqrt (n:ℝ)≤(quantumThreshold n ε₀:ℝ)) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0<ε → ε≤ε₀ →
      (n:ℝ)/2+a*min (n:ℝ) (Real.sqrt ((n:ℝ)*Real.log (1/ε)))≤
          (quantumThreshold n ε:ℝ) ∧
      (quantumThreshold n ε:ℝ)≤
        (n:ℝ)/2+2*min (n:ℝ) (Real.sqrt ((n:ℝ)*Real.log (1/ε))) := by
  obtain ⟨a,ha,hh⟩ := quantumThreshold_uniform_of_fixed_lower hc hfixed
  refine ⟨a,ha,?_⟩
  filter_upwards [hh] with n hn
  intro ε hε hεle
  have hlog : Real.log ε≤ -1 := by
    have hl := Real.log_le_log hε (hεle.trans hε₀)
    simpa only [Real.log_exp] using hl
  have he : Real.exp (-(-Real.log ε))=ε := by
    simpa only [neg_neg] using Real.exp_log hε
  have h := hn (-Real.log ε) (by linarith) (show Real.exp (-(-Real.log ε))≤ε₀ by rw [he]; exact hεle)
  have heL : Real.log (1/ε)= -Real.log ε := by simp
  simpa only [he,heL] using h

#print axioms quantumThreshold_uniform_epsilon_of_fixed_lower
#print axioms quantumThreshold_error_antitone
#print axioms quantumThreshold_uniform_of_fixed_lower
end AiMath.Quantum
