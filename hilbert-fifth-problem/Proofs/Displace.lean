module
public import Proofs.Regular
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical InnerProductSpace Module
open scoped Pointwise ENNReal RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]


namespace Action
variable (π : Action G E)
omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [CompleteSpace E] in
theorem large {V : Submodule ℝ E} (inv : ∀ g, ∀ x ∈ V, π.act g x ∈ V)
    {g : G} {x : E} (hx : x ∈ V) (ne : π.act g x ≠ x) :
    ∃ k : ℕ, ∃ v : V, ‖v‖ = 1 ∧ 1/2 ≤ ‖π.act (g^k) v - (v:E)‖ := by
  by_contra! h
  have sm (k : ℕ) (y : E) (hy : y ∈ V) :
      ‖π.act (g^k) y - y‖ ≤ ‖y‖ / 2 := by
    by_cases z : y = 0
    · simp [z]
    have p := norm_pos_iff.mpr z
    have e := h k ⟨‖y‖⁻¹ • y,V.smul_mem _ hy⟩ (by
      change ‖‖y‖⁻¹ • y‖ = 1
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p.ne'])
    dsimp at e
    rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_lt_iff₀ p] at e
    linarith
  let d (k : ℕ) := π.act (g^k) x - x
  have grow (k : ℕ) : (3/2:ℝ) * ‖d k‖ ≤ ‖d (k+k)‖ := by
    have a := sm k (d k) (V.sub_mem (inv _ x hx) hx)
    have r : d k + d k = d (k+k) - (π.act (g^k) (d k) - d k) := by
      unfold d
      rw [pow_add,π.mul,map_sub]
      abel
    have t := norm_sub_le (d (k+k)) (π.act (g^k) (d k) - d k)
    rw [← r,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num)] at t
    linarith
  have p : 0 < ‖d 1‖ := by simpa [d,sub_eq_zero] using norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖x‖ / ‖d 1‖) (by norm_num : (1:ℝ) < 3/2)
  have l (m : ℕ) : ∃ k : ℕ, (3/2:ℝ)^m * ‖d 1‖ ≤ ‖d k‖ := by
    induction m with
    | zero => exact ⟨1,by simp⟩
    | succ m ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k+k,by rw [pow_succ',mul_assoc]; exact (mul_le_mul_of_nonneg_left hk
        (by norm_num)).trans (grow k)⟩
  obtain ⟨k,hk⟩ := l n
  have a : ‖d k‖ ≤ ‖x‖ / 2 := sm k x hx
  linarith [(div_lt_iff₀ p).mp hn,norm_nonneg x]
end Action
end Gleason
