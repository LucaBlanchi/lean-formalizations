module

public import Matrices.AlternatingSum
public import Mathlib.Analysis.Asymptotics.Basic

@[expose] public section

namespace Matrices
open Finset Module Submodule Filter
noncomputable section

theorem singularAlternating_rank {T : ℝ} (ht : 0 ≤ T) {A : IntSquare 6}
    (h : A ∈ singularAlternating T) : A = 0 ∨ finrank ℚ (alternatingSupport A) = 2 ∨
      finrank ℚ (alternatingSupport A) = 4 := by
  obtain ⟨hb,ha,hd⟩ := mem_singularAlternating.mp h
  obtain ⟨Z,hz,hi,_⟩ := alternating_factor ha rfl (altPlace A rfl).basis ht hb
  obtain ⟨k,hk⟩ := alternating_factor_even hz hi
  have hle : finrank ℚ (alternatingSupport A) ≤ 6 := by
    rw [alternatingSupport_dim]
    exact Matrix.rank_le_width _
  have hn : finrank ℚ (alternatingSupport A) ≠ 6 := by
    rw [alternatingSupport_dim]
    intro he
    apply alternating_det_ne_zero _ he
    change ((Int.castRingHom ℚ).mapMatrix A).det = 0
    rw [← RingHom.map_det,hd,map_zero]
  by_cases he : finrank ℚ (alternatingSupport A) = 0
  · left
    have hh := Submodule.finrank_eq_zero.mp he
    ext i j
    have hm : (A.map (Int.castRingHom ℚ)).col j ∈ alternatingSupport A :=
      subset_span (Set.mem_range_self _)
    rw [hh,Submodule.mem_bot] at hm
    exact Int.cast_injective (α := ℚ) (by simpa using congrFun hm i)
  · omega

def singularAlternatingRank (r : ℕ) (T : ℝ) :=
  (singularAlternating T).filter (fun A => finrank ℚ (alternatingSupport A) = r)

theorem alternating_rank_four_upper {T : ℝ} (ht : 1 ≤ T) :
    ((singularAlternatingRank 4 T).card : ℝ) ≤ altRankConst 4 12 * T^12 := by
  apply alternating_rank_size 12 ht _ _ _ (altDefectFour (altBudget 6 4 T))
  · exact fun hm ha hp hb he => altDefectFour_inj hm ha hp hb he
  · exact fun hm ha => altDefectFour_le hm ha
  · intro A h
    obtain ⟨hb,ha,_⟩ := mem_singularAlternating.mp (mem_filter.mp h).1
    exact ⟨ha,hb⟩
  · exact fun _ h => (mem_filter.mp h).2

theorem alternating_rank_two_upper {T : ℝ} (ht : 1 ≤ T) :
    ((singularAlternatingRank 2 T).card : ℝ) ≤ altRankConst 2 6 * T^6 := by
  apply alternating_rank_size 6 ht _ _ _ (altDefectTwo (altBudget 6 2 T))
  · exact fun hm ha hp hb he => altDefectTwo_inj hm ha hp hb he
  · exact fun hm ha => altDefectTwo_le hm ha
  · intro A h
    obtain ⟨hb,ha,_⟩ := mem_singularAlternating.mp (mem_filter.mp h).1
    exact ⟨ha,hb⟩
  · exact fun _ h => (mem_filter.mp h).2

def alternatingSixConstant : ℝ := 1 + altRankConst 2 6 + altRankConst 4 12

theorem singularAlternating_upper {T : ℝ} (ht : 1 ≤ T) :
    ((singularAlternating T).card : ℝ) ≤ alternatingSixConstant * T^12 := by
  have hs : singularAlternating T ⊆ {0} ∪ singularAlternatingRank 2 T ∪
      singularAlternatingRank 4 T := by
    intro A h
    rcases singularAlternating_rank (zero_le_one.trans ht) h with h₀|h₂|h₄
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr h₀))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,h₂⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨h,h₄⟩)
  have he := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_singleton] at he
  have hR := Nat.cast_le (α := ℝ) |>.mpr he
  simp only [Nat.cast_add,Nat.cast_one] at hR
  unfold alternatingSixConstant
  rw [add_mul,add_mul,one_mul]
  exact hR.trans (add_le_add (add_le_add (one_le_pow₀ ht) ((alternating_rank_two_upper ht).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) (altRankConst_nonneg _ _))))
    (alternating_rank_four_upper ht))

theorem singularAlternating_isBigO :
    (fun T => ((singularAlternating T).card : ℝ)) =O[atTop] (fun T : ℝ => T^12) := by
  refine Asymptotics.IsBigO.of_bound alternatingSixConstant ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)]
  exact singularAlternating_upper ht

end
end Matrices
