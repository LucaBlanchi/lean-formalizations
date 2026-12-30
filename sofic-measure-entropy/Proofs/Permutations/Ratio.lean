module
public import Proofs.Permutations.Injection

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names

open Equiv Topology
variable {G A : Type} [Group G] {B : ℕ → Type} [∀ p, Fintype (B p)]
    {V : Type} [Fintype V] {π : ∀ p : ℕ, A → B p} {d : (G → A) → (G → A) → ℝ}
    {μ : Set (G → A) → ℝ}

omit [Group G] in
theorem log_cost [Nonempty V] {D : Type} [Fintype D]
    (x : V → D) {n m j : ℕ} (hm : 0 < m)
    (hc : m ≤ n * (SoficEntropy.ball x j).card) {η t : ℝ}
    (hj : (j:ℝ) ≤ η * Fintype.card V) (ht : 0 < t) (ht' : t ≤ 1) :
    rate (Fintype.card V) m ≤ rate (Fintype.card V) n +
      ((Fintype.card D * t - η * Real.log t : ℝ) : EReal) := by
  let k := (SoficEntropy.ball x j).card
  have hn : n ≠ 0 := left_ne_zero_of_mul (hm.trans_le hc).ne'
  have hk : k ≠ 0 := right_ne_zero_of_mul (hm.trans_le hc).ne'
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h := Real.log_le_log hm' (Nat.cast_le (α := ℝ) |>.mpr hc)
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hn) (by exact_mod_cast hk)] at h
  rw [rate,ite_eq_right hm.ne',rate,ite_eq_right hn,← EReal.coe_add,EReal.coe_le_coe_iff,
    div_le_iff₀ hN, add_mul,div_mul_cancel₀ _ hN.ne']
  linarith only [h,ball_bound x j t ht ht',mul_le_mul_of_nonpos_right hj
    (Real.log_nonpos ht.le ht')]

theorem upper_pack (hc : Compatible π d) {ε : ℝ} {F : Finset G} {p : ℕ}
    (hf : ∀ x y, agrees π F p x y → d x y < ε)
    (t : Test G) {η r : ℝ} (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ u : Test G, ∀ {V : Type} [Fintype V] [Nonempty V] (σ : G →* Perm V),
      pack π d μ ε u σ ≤ rate (Fintype.card V) (words π μ p t σ).card +
        ((Fintype.card (F → B p) * r - η * Real.log r : ℝ) : EReal) := by
  obtain ⟨u,hu⟩ := repair (μ := μ) hc F p t hη
  refine ⟨u,?_⟩
  intro V _ _ σ
  refine iSup_le fun S => iSup_le fun hs => ?_
  by_cases he : S.Nonempty
  · obtain ⟨w,j,_,hj,hk⟩ := compressed_card hf hs he (hu σ hs)
    exact log_cost _ (card_pos.mpr he) hk hj hr hr'
  · simp [rate,not_nonempty_iff_eq_empty.mp he]


end Names

end SoficEntropy.Permutations
