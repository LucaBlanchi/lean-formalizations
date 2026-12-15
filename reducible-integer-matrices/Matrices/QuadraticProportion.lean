module

public import Matrices.BadPatternRate
public import Matrices.RemainderUpper

@[expose] public section


open Real Filter
namespace Matrices

private theorem remainder_fraction_bound {R F I G B T C D L : ℝ} {e : ℕ}
    (ht : 0 < T) (hc : 0 ≤ C) (hL : 0 < L)
    (hU : R ≤ F + C * T^e * L)
    (hI : T^(e+1) * L ≤ D * I) (hd : 0 < D)
    (hR : I ≤ R) (hG : G ≤ I) (hF : F ≤ G+B) (hb : 0 ≤ B) :
    1 - (B / I + C * D / T) ≤ G / R ∧ G / R ≤ 1 := by
  have hi := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hI) hd.le
  have hr := hi.trans_le hR
  refine ⟨?_,(div_le_one hr).mpr (hG.trans hR)⟩
  have h1 : B ≤ B / I * R := by
    calc
      _ = B / I * I := (div_mul_cancel₀ _ hi.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)
  have h2 : C * T^e * L ≤ C * D / T * R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    have h := hI.trans (mul_le_mul_of_nonneg_left hR hd.le)
    rw [pow_succ] at h
    nlinarith only [mul_le_mul_of_nonneg_left h hc]
  rw [le_div_iff₀ hr]
  linarith only [h1,h2,hU,hF]

/-- Passing from the raw coprime split count to the actual remainder costs
one power of T outside the Galois sieve. -/
theorem BadPatternRate.quadratic_proportion {n : ℕ} (hn : 4 ≤ n) (b : Body)
    (h : BadPatternRate n ![2,n-2] b) :
    Tendsto (fun T => (goodPatternCount n ![2,n-2] b T true : ℝ) /
      ((reducibleCount n b T : ℝ) - eigenvalueCount n b T)) atTop (nhds 1) := by
  let k := ![2,n-2]
  have hk : ∀ i, 1 ≤ k i := by
    intro i
    fin_cases i <;> simp [k]; omega
  have hs : (∑ i, k i) = n := by simp [k,Fin.sum_univ_two]; omega
  obtain ⟨C,hC,hU⟩ := quadratic_remainder_bound hn b
  obtain ⟨D,hD,hI⟩ := pattern_lower n b (by decide : 1 ≤ 2) k hk hs
  have hz := (h.proportions n (by decide) k hk hs b true).1
  have hd : Tendsto (fun T : ℝ => C * D / T) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim := tendsto_const_nhds (x := (1:ℝ)) |>.sub (hz.add hd)
  rw [add_zero,sub_zero] at hlim
  have hbounds : ∀ᶠ T : ℝ in atTop,
      1 - ((badPatternCount n k b T : ℝ) / patternCount n k b T true + C * D / T) ≤
        (goodPatternCount n k b T true : ℝ) / ((reducibleCount n b T : ℝ) - eigenvalueCount n b T)
      ∧ (goodPatternCount n k b T true : ℝ) /
        ((reducibleCount n b T : ℝ) - eigenvalueCount n b T) ≤ 1 := by
    filter_upwards [hI,eventually_ge_atTop (2:ℝ)] with T hT ht
    have hlog := log_pos (show 1 < T by linarith)
    have hT0 : 0 < T := by linarith
    have hsq : 2*n ≤ n^2 := by nlinarith
    have he : n^2-crossDegree k = n^2+3-2*n+1 := by
      rw [show crossDegree k = 2*(n-2) from crossDegree_two _ _]
      omega
    rw [he,show 2-1 = (1:ℕ) by decide,pow_one] at hT
    have hh := (good_pattern_bounds n k b T false).2
    rw [good_pattern_irreducible n k hk b T] at hh
    rw [← Nat.cast_sub (eigenvalueCount_le_reducibleCount (by omega) b T)]
    exact remainder_fraction_bound hT0 hC hlog (hU ht).2 hT hD
      (Nat.cast_le.mpr (hU ht).1) (Nat.cast_le.mpr (good_pattern_bounds n k b T true).1)
      (by exact_mod_cast hh) (Nat.cast_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

end Matrices

