module

public import Matrices.FrameLast
public import Matrices.FrameBounds
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace Matrices.ReducedFrame
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}

theorem mem_prefix_of_small (h : ReducedFrame v w u) (j : Fin n) {x : E}
    (hx : x ∈ span ℤ (Set.range v)) (hs : 2^n * ‖x‖ < ‖w j‖) :
    x ∈ span ℝ (Set.range fun i : Fin j.val => v (Fin.castLE (Nat.le_of_lt j.isLt) i)) := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have hc : ∀ i, c i ≠ 0 → i < j := by
    intro i hi
    have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    let m := s.max' ⟨i,his⟩
    have hmm : m ∈ s := Finset.max'_mem _ _
    have hl : ∀ a, m < a → c a = 0 := by
      intro a ha
      by_contra hn
      exact ha.not_ge (Finset.le_max' s a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    by_contra hn
    have hm : j ≤ m := (le_of_not_gt hn).trans (Finset.le_max' s i his)
    apply hs.not_ge
    refine (h.norm_w_le hm).trans ?_
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
      (h.norm_le_of_last_nonzero c m (Finset.mem_filter.mp hmm).2 hl)
      (norm_nonneg _) (by positivity)
  apply Submodule.sum_mem
  intro i _
  by_cases hi : c i = 0
  · rw [hi,zero_smul]; exact zero_mem _
  rw [← Int.cast_smul_eq_zsmul ℝ]
  apply Submodule.smul_mem
  exact subset_span ⟨⟨i.val,hc i hi⟩,rfl⟩

theorem small_span_rank [Module.Finite ℝ E] (h : ReducedFrame v w u) (j : Fin n) :
    finrank ℝ (span ℝ {x : E | x ∈ span ℤ (Set.range v) ∧ 2^n * ‖x‖ < ‖w j‖}) ≤ j.val := by
  let b := fun i : Fin j.val => v (Fin.castLE (Nat.le_of_lt j.isLt) i)
  have hs : span ℝ {x : E | x ∈ span ℤ (Set.range v) ∧ 2^n * ‖x‖ < ‖w j‖} ≤
      span ℝ (Set.range b) := span_le.mpr fun _ hx => h.mem_prefix_of_small j hx.1 hx.2
  exact (Submodule.finrank_mono hs).trans (by simpa only [Fintype.card_fin] using (show finrank ℝ (span ℝ (Set.range b)) ≤ Fintype.card (Fin j.val) from finrank_range_le_card (R := ℝ) b))

theorem large_span_rank [Module.Finite ℝ E] (h : ReducedFrame v w u)
    (hv : LinearIndependent ℝ v) (j : Fin n) :
    j.val + 1 ≤ finrank ℝ (span ℝ {x : E | x ∈ span ℤ (Set.range v) ∧
      ‖x‖ ≤ n * (2:ℝ)^n * (2:ℝ)^n * ‖w j‖}) := by
  let f : Fin (j.val+1) → Fin n := Fin.castLE j.isLt
  have hf : Function.Injective f := by intro i k he; exact Fin.ext (congrArg (fun z : Fin n => z.val) he)
  have he : finrank ℝ (span ℝ (Set.range (v ∘ f))) = j.val+1 := by
    simpa using finrank_span_eq_card (hv.comp f hf)
  refine he.ge.trans (Submodule.finrank_mono (span_mono ?_))
  rintro _ ⟨i,rfl⟩
  refine ⟨subset_span (Set.mem_range_self _), (h.norm_v_le (f i)).trans ?_⟩
  have hij : f i ≤ j := Nat.le_of_lt_succ i.isLt
  rw [mul_assoc (↑n * (2:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left ((h.norm_w_le hij).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (norm_nonneg _))) (by positivity)
end Matrices.ReducedFrame
