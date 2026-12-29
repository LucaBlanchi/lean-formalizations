module
public import Proofs.Expansion
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]


theorem sq_tail (P : Finset ℕ) {w : ℕ} (a : 0 < w) (h : ∀ p ∈ P, w < p) :
    ∑ p ∈ P, (1:ℝ)/(p:ℝ)^2 ≤ 1/(w:ℝ) := by
  induction P using Finset.strongInductionOn generalizing w with
  | _ P ih =>
    by_cases ne : P.Nonempty
    · obtain ⟨p,hp,u⟩ := P.exists_min_image id ne
      have wp := h p hp
      have g : ∀ i ∈ P.erase p, p < i := by
        intro i hi
        exact lt_of_le_of_ne (u _ (mem_of_mem_erase hi)) (Ne.symm (mem_erase.mp hi).1)
      have t := ih _ (erase_ssubset hp) (a.trans wp) g
      rw [← add_sum_erase P _ hp]
      refine (add_le_add_right t _).trans ?_
      have pw : (w:ℝ) + 1 ≤ p := by exact_mod_cast wp
      have pp : (0:ℝ) < p := by exact_mod_cast a.trans wp
      have po : (0:ℝ) < w := by positivity
      field_simp
      nlinarith
    simp [not_nonempty_iff_eq_empty.mp ne]

theorem small_tail (t : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ P : Finset ℕ, (∀ i ∈ P, w < i) →
      (∏ i ∈ P, (1+loss i * 4^t))-1 < ε := by
  have g : Tendsto (fun w : ℕ => (1:ℝ) / w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have r := ((g.mul_const (8*4^t)).rexp.sub_const 1)
  simp only [zero_mul,Real.exp_zero,sub_self] at r
  filter_upwards [r.eventually (gt_mem_nhds p),eventually_gt_atTop 0] with w h hw P e
  apply lt_of_le_of_lt _ h
  refine sub_le_sub ?_ le_rfl
  refine (Real.prod_one_add_le_exp_sum P (f:=fun i => loss i * 4^t)
    (fun i => by unfold loss; positivity)).trans (Real.exp_le_exp.mpr ?_)
  have v := mul_le_mul_of_nonneg_right (sq_tail P hw e) (by positivity : 0 ≤ (8:ℝ)*4^t)
  rw [sum_mul] at v
  exact le_trans (sum_le_sum fun i _ => by unfold loss; exact le_of_eq (by ring)) v

end SimplexRemoval.Sieve
