module

public import Matrices.FlagIncidenceLower
public import Matrices.FlagDegrees

@[expose] public section


namespace Matrices
open Matrix Module MeasureTheory Metric Finset Filter Real
noncomputable section

theorem flagEntryDimension_eq {r : ℕ} (m : Fin (r+1) → ℕ) :
    flagEntryDimension m = (∑ i, m i)^2 - crossDegree m := by
  rw [flagEntryDimension,upperPair_sum (fun i j => m i * m j), crossDegree]
  simp only [sum_filter]

def flagBallVolume (d : ℕ) := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem flagBallVolume_pos (d : ℕ) : 0 < flagBallVolume d := by
  rw [flagBallVolume,measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne'
    isBounded_ball.measure_lt_top.ne

theorem pattern_lower_sum {r p : ℕ} [Fact p.Prime] (m : Fin (r+1) → ℕ)
    (hm : ∀ i, 0 < m i) (b : Body)
    (B : FlagDiagonal m (ZMod p)) (hb : HasCyclicLabels m B)
    {T : ℝ} (ht : (2 * p * cellHeightCost (flagEntryDimension m))^2 ≤ T)
    (s : Finset (Fin r → RatSpace (∑ i, m i)))
    (hs : ∀ F ∈ s, flagSteps m ⊥ F ∧ chainHeight m F ≤ Real.sqrt T) :
    let d := flagEntryDimension m
    T^d * (∑ F ∈ s, 1 / chainHeight m F) ≤
      ((2:ℝ)^d * p^d * (r+1).factorial / flagBallVolume d) *
      (patternCount (∑ i, m i) m b T true : ℝ) := by
  classical
  intro d
  choose! t ht' hc using fun F hF => flagEntry_lower m hm b B hb F (hs F hF).1 ht (hs F hF).2
  have hcount := flag_incidence_sum hm rfl b T s (fun F hF => (hs F hF).1) t ht'
  have hvol := flagBallVolume_pos d
  have hcount' : (∑ F ∈ s, ((t F).card : ℝ)) ≤
      (patternCount (∑ i, m i) m b T true : ℝ) * (r+1).factorial := by exact_mod_cast hcount
  calc
    _ ≤ ((2:ℝ)^d * p^d / flagBallVolume d) * ∑ F ∈ s, ((t F).card : ℝ) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro F hF
      have hh : (T/2)^d * flagBallVolume d ≤ ((t F).card : ℝ) * (p^d * chainHeight m F) :=
        hc F hF
      have hf := chainHeight_pos m F
      rw [div_pow] at hh
      field_simp at hh ⊢
      linarith
    _ ≤ ((2:ℝ)^d * p^d / flagBallVolume d) *
      ((patternCount (∑ i, m i) m b T true : ℝ) * (r+1).factorial) :=
      mul_le_mul_of_nonneg_left hcount' (by positivity)
    _ = _ := by ring

def PatternLower (n : ℕ) (b : Body) : Prop :=
  ∀ {r : ℕ}, 1 ≤ r → ∀ k : Fin r → ℕ, (∀ i, 1 ≤ k i) → (∑ i, k i) = n →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      T^(n^2-crossDegree k) * (log T)^(r-1) ≤ C * (patternCount n k b T true : ℝ)

theorem pattern_lower (n : ℕ) (b : Body) : PatternLower n b := by
  rintro (_|r) hr m hm hn
  · omega
  subst n
  obtain ⟨p,hp,B,hB⟩ := cyclic_labels_exist m
  let _ : Fact p.Prime := hp
  obtain ⟨C,hC,h⟩ := weighted_flag_lower m hm rfl
  let d := flagEntryDimension m
  have hvol := flagBallVolume_pos d
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.out.pos
  refine ⟨C * ((2:ℝ)^d * p^d * (r+1).factorial / flagBallVolume d), by positivity, ?_⟩
  filter_upwards [h,eventually_ge_atTop ((2 * (p:ℝ) * cellHeightCost d)^2)] with T hh ht
  obtain ⟨s,hs,hlog⟩ := hh
  have hT := (sq_nonneg _).trans ht
  rw [← flagEntryDimension_eq, Nat.add_sub_cancel]
  have hsum := pattern_lower_sum m hm b B hB ht s hs
  calc
    _ ≤ T^d * (C * ∑ F ∈ s, 1 / chainHeight m F) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = C * (T^d * ∑ F ∈ s, 1 / chainHeight m F) := mul_left_comm _ _ _
    _ ≤ _ := by rw [mul_assoc C]; exact mul_le_mul_of_nonneg_left hsum hC.le

end
end Matrices
