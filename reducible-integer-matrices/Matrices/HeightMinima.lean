module

public import Matrices.RationalHeightLower
public import Matrices.IntegerMinimum
public import Matrices.MinimaProduct

@[expose] public section


namespace Matrices
open Submodule Module

variable {n : ℕ} (P : Submodule ℚ (Fin n → ℚ))

theorem section_minimum {x : euclideanSpan P} (hx : x ∈ euclideanSection P) (h0 : x ≠ 0) :
    1 ≤ ‖x‖ :=
  euclidean_integer_minimum (x := x.val) hx (fun h => h0 (Subtype.ext h))

/-- Every genuine successive minimum is at least one. -/
theorem one_le_section_successive {i : ℕ} (hi : i < finrank ℚ P) :
    1 ≤ successive (euclideanSection P) i := by
  obtain ⟨v,w,u,h,hv,hs⟩ := euclideanSection_reduced P
  have he := h.large_span_rank hv ⟨i,hi⟩
  rw [hs] at he
  unfold successive
  refine le_csInf ⟨_, ?_, he⟩ ?_
  · positivity
  intro t ht
  by_contra! hlt
  have hb : span ℝ {x : euclideanSpan P | x ∈ euclideanSection P ∧ ‖x‖ ≤ t} = ⊥ := by
    apply eq_bot_iff.mpr
    apply span_le.mpr
    intro x hx
    apply (Submodule.mem_bot ℝ).mpr
    exact by_contra fun hn => hlt.not_ge ((section_minimum P hx.1 hn).trans hx.2)
  have he' := ht.2
  rw [hb, finrank_bot] at he'
  omega

/-- Beyond the rank the defining set is empty, with real infimum zero. -/
theorem section_successive_out_of_range {i : ℕ} (hi : finrank ℚ P ≤ i) :
    successive (euclideanSection P) i = 0 := by
  unfold successive
  have he : {t : ℝ | 0 ≤ t ∧ i + 1 ≤ finrank ℝ
      (span ℝ {x : euclideanSpan P | x ∈ euclideanSection P ∧ ‖x‖ ≤ t})} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro t ht
    exact Nat.not_succ_le_self i (ht.2.trans ((Submodule.finrank_le _).trans
      ((euclideanSpan_finrank P).le.trans hi)))
  rw [he, Real.sInf_empty]

theorem section_successive_le_height {d : ℕ} (hd : finrank ℚ P = d) (i : ℕ) :
    successive (euclideanSection P) i ≤ ((d : ℝ) * 2^d * 2^d)^d * rationalHeight P := by
  by_cases hi : i < d
  · refine le_trans ?_ (minima_product (euclideanSection P) (euclideanSection_span P)
      ((euclideanSpan_finrank P).trans hd)).2
    let j : Fin d := ⟨i,hi⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact le_mul_of_one_le_right (zero_le_one.trans (one_le_section_successive P (hd.symm ▸ hi)))
      (Finset.one_le_prod₀ fun k _ => one_le_section_successive P (k.isLt.trans_eq hd.symm))
  · rw [section_successive_out_of_range P (hd.le.trans (le_of_not_gt hi))]
    exact mul_nonneg (by positivity) (zero_le_one.trans (one_le_rationalHeight P))

theorem last_minimum_le_height {d : ℕ} (hd : finrank ℚ P = d) :
    successive (euclideanSection P) (d - 1) ≤ ((d : ℝ) * 2^d * 2^d)^d * rationalHeight P :=
  section_successive_le_height P hd (d - 1)

end Matrices
