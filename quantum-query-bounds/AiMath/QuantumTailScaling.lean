module

public import AiMath.QuantumTailTaylor

@[expose] public section

namespace AiMath.Quantum

/-- The square-root normalization used by moderate deviations. -/
theorem centered_fraction_scaling {N L a : ℝ} (hN : 0<N) (hL : 0<L) :
    a/N = (a/Real.sqrt (N*L))*Real.sqrt (L/N) := by
  have hr : Real.sqrt N≠0 := (Real.sqrt_pos.mpr hN).ne'
  have hl : Real.sqrt L≠0 := (Real.sqrt_pos.mpr hL).ne'
  symm
  calc
    _ = a/(Real.sqrt N)^2 := by
      rw [Real.sqrt_mul hN.le, Real.sqrt_div hL.le]
      field_simp <;> ring
    _ = _ := by rw [Real.sq_sqrt hN.le]

theorem query_fraction_centered {n q : ℕ} (hn : 0<n) :
    (q:ℝ)/(n:ℝ)-1/2 = ((q:ℝ)-(n:ℝ)/2)/(n:ℝ) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  field_simp <;> ring

theorem query_scaled_square {n q : ℕ} (hn : 0<n) {L : ℝ} (hL : 0<L) :
    ((n:ℝ)/L)*((q:ℝ)/(n:ℝ)-1/2)^2 =
      (((q:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L))^2 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [query_fraction_centered hn]
  simp only [div_pow]
  rw [Real.sq_sqrt (mul_nonneg hnR.le hL.le)]
  field_simp <;> ring

theorem tilted_scaled_center {n q : ℕ} (hn : 0<n) {L : ℝ} (hL : 0<L) :
    Real.sqrt ((n:ℝ)/L)*(tiltedParameter n q-1/2) =
      ((q:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L)+
        (Real.sqrt ((n:ℝ)*L))⁻¹+(Real.sqrt L)⁻¹ := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hr : Real.sqrt (n:ℝ)≠0 := (Real.sqrt_pos.mpr hnR).ne'
  have hl : Real.sqrt L≠0 := (Real.sqrt_pos.mpr hL).ne'
  have hfrac : tiltedParameter n q-1/2 =
      ((q:ℝ)-(n:ℝ)/2+1+Real.sqrt (n:ℝ))/(n:ℝ) := by
    apply (eq_div_iff hnR.ne').mpr
    have he := tiltedParameter_mean (q:=q) hn
    linarith
  rw [hfrac, Real.sqrt_div hnR.le, Real.sqrt_mul hnR.le]
  have hden : ((q:ℝ)-(n:ℝ)/2+1+Real.sqrt (n:ℝ))/(n:ℝ) =
      ((q:ℝ)-(n:ℝ)/2+1+Real.sqrt (n:ℝ))/(Real.sqrt (n:ℝ))^2 := by
    rw [Real.sq_sqrt hnR.le]
  rw [hden]
  field_simp <;> ring

theorem tilted_scaled_square {n q : ℕ} (hn : 0<n) {L : ℝ} (hL : 0<L) :
    ((n:ℝ)/L)*(tiltedParameter n q-1/2)^2 =
      (Real.sqrt ((n:ℝ)/L)*(tiltedParameter n q-1/2))^2 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [mul_pow, Real.sq_sqrt (div_nonneg hnR.le hL.le)]

theorem tilted_odds_correction_scaling {n q : ℕ} (hn : 0<n) {L : ℝ} (hL : 0<L) :
    (Real.sqrt (n:ℝ)/L)*(tiltedParameter n q-1/2) =
      (Real.sqrt ((n:ℝ)/L)*(tiltedParameter n q-1/2))*(Real.sqrt L)⁻¹ := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hl : Real.sqrt L≠0 := (Real.sqrt_pos.mpr hL).ne'
  rw [Real.sqrt_div hnR.le]
  have hden : L=(Real.sqrt L)^2 := (Real.sq_sqrt hL.le).symm
  calc
    _ = (Real.sqrt (n:ℝ)/(Real.sqrt L)^2)*(tiltedParameter n q-1/2) := by
      rw [Real.sq_sqrt hL.le]
    _ = _ := by field_simp <;> ring

#print axioms tilted_scaled_center
end AiMath.Quantum
