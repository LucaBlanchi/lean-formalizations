module

public import AiMath.QuantumProbabilityBiased

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators Classical

theorem biasedProbability_compl {n : ℕ} (p : ℝ) (E : (Fin n → Bool) → Prop) :
    biasedProbability p (fun w => ¬E w) = 1-biasedProbability p E := by
  unfold biasedProbability
  calc
    _ = biasedMean p (fun w : Fin n → Bool => 1-(if E w then 1 else 0)) := by
      congr 1
      funext w
      by_cases h : E w <;> simp [h]
    _ = _ := by rw [biasedMean_sub, biasedMean_one]

theorem biasedProbability_mono {n : ℕ} {p : ℝ} (hp : 0≤p) (hp1 : p≤1)
    {E F : (Fin n → Bool) → Prop} (hEF : ∀ w, E w → F w) :
    biasedProbability p E≤biasedProbability p F := by
  apply biasedMean_mono hp hp1
  intro w
  by_cases he : E w <;> by_cases hf : F w <;> simp_all

/-- Weighted finite Markov inequality, derived from the product density. -/
theorem biasedProbability_markov {n : ℕ} {p : ℝ} (hp : 0≤p) (hp1 : p≤1)
    (X : (Fin n → Bool) → ℝ) (hX : ∀ w, 0≤X w) {u : ℝ} (hu : 0<u) :
    biasedProbability p (fun w => u≤X w)≤biasedMean p X/u := by
  unfold biasedProbability
  calc
    _ ≤ biasedMean p (fun w => X w/u) := by
      apply biasedMean_mono hp hp1
      intro w
      split_ifs with h
      · exact (le_div_iff₀ hu).mpr (by simpa using h)
      · exact div_nonneg (hX w) hu.le
    _ = _ := by
      simp_rw [div_eq_mul_inv, mul_comm (X _)]
      rw [biasedMean_mul]
      ring

/-- Chebyshev's bound for the actual Bernoulli product count. -/
theorem biased_count_chebyshev {n : ℕ} {p : ℝ} (hp : 0≤p) (hp1 : p≤1)
    {s : ℝ} (hs : 0<s) :
    biasedProbability p (fun w : Fin n → Bool => s≤|realBitCount w-n*p|) ≤
      (n:ℝ)*p*(1-p)/s^2 := by
  have h := biasedProbability_markov hp hp1
    (fun w : Fin n → Bool => (realBitCount w-n*p)^2) (fun _ => sq_nonneg _) (sq_pos_of_pos hs)
  rw [biasedMean_count_variance] at h
  calc
    _ ≤ biasedProbability p (fun w : Fin n → Bool => s^2≤(realBitCount w-n*p)^2) := by
      apply biasedProbability_mono hp hp1
      intro w hw
      nlinarith [sq_abs (realBitCount w-n*p)]
    _ ≤ _ := h

/-- The central tilted interval has mass at least 3/4. -/
theorem biased_count_central_mass {n : ℕ} (hn : 0<n) {p : ℝ}
    (hp : 0≤p) (hp1 : p≤1) :
    3/4 ≤ biasedProbability p (fun w : Fin n → Bool =>
      |realBitCount w-n*p|≤Real.sqrt n) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnR
  have htail := biased_count_chebyshev (n:=n) hp hp1 hs
  rw [Real.sq_sqrt hnR.le] at htail
  have hbad : biasedProbability p (fun w : Fin n → Bool =>
      ¬|realBitCount w-n*p|≤Real.sqrt n) ≤ 1/4 := by
    calc
      _ ≤ biasedProbability p (fun w : Fin n → Bool =>
          Real.sqrt n≤|realBitCount w-n*p|) :=
        biasedProbability_mono hp hp1 (fun _ h => (lt_of_not_ge h).le)
      _ ≤ (n:ℝ)*p*(1-p)/n := htail
      _ ≤ _ := by
        have he : (n:ℝ)*p*(1-p)/n=p*(1-p) := by field_simp <;> ring
        rw [he]
        nlinarith [sq_nonneg (p-1/2)]
  rw [biasedProbability_compl] at hbad
  linarith

#print axioms biased_count_central_mass
end AiMath.Quantum
