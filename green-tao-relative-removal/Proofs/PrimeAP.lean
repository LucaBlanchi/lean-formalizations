module
public import Proofs.Window
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]
open Box
variable {k N : ℕ} {L : Pattern (Fin k)}


theorem wt_mean [NeZero N] (hk : 2 ≤ k) {b : ℕ} {ε : ℝ} (p : ε ≤ 1)
    (e : Stone.Near (weights w R b N k) ε) :
    (𝔼 x : ZMod N, weight (large w R) R (primorial w) b x) ≤ 2 := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have hc : coeffs N k j = coeffs N k i + 1 := by simp [coeffs,i,j]
  have t := (abs_lt.mp (e.2.2 _ (valid_alone base_valid i))).2
  rw [Box.val,pair_mean] at t
  simp [alone_eq,one_copy] at t
  rw [← AP.form_uniform hc i]
  change (𝔼 x, weights w R b N k i x) ≤ 2
  linarith

theorem sieve_ap (hk : 2 ≤ k) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w : ℕ in atTop, ∀ᶠ R : ℕ in atTop, ∀ (N : ℕ) [NeZero N], R^(power k) ≤ primorial w * N →
      ∀ (b : ℕ) (f : ZMod N → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ (R:ℝ)) →
      (∀ x, f x ≤ weight (large w R) R (primorial w) b x) →
      δ ≤ 𝔼 x, f x → ∃ a d : ZMod N, d ≠ 0 ∧ ∀ i : Fin k, 0 < f (a + coeffs N k i * d) := by
  obtain ⟨γ,hγ,wit⟩ := AP.majorant_removal (Fin k) (by positivity : 0 ≤ 1/(δ/2))
  filter_upwards [window hk (lt_min hγ zero_lt_one)] with w hw
  have hp := power_gt k
  filter_upwards [hw,small_error (primorial w) 1 (by omega : k < power k)
    (by positivity : (0:ℝ) < (δ/4)^k*γ)] with R r u N _ v b f a h q d
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have hc : coeffs N k j = coeffs N k i + 1 := by simp [coeffs,i,j]
  have e := r N v b
  refine AP.progressions hc a q hd d (wt_mean hk (min_le_right _ _) e)
    (wit _ _ _ ⟨e.1,e.2.1,fun P t => (e.2.2 P t).trans_le (min_le_left _ _)⟩) ?_
  rw [Fintype.card_fin,ZMod.card]
  have y := u N v
  rw [one_mul] at y
  have g : (𝔼 x, f x ^ k / (N:ℝ)) ≤ 𝔼 _ : ZMod N, (R:ℝ)^k / N :=
    expect_le_expect fun x _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ (a x) (h x) _) (by positivity)
  rw [expect_const univ_nonempty] at g
  exact g.trans_lt y

end SimplexRemoval.Sieve
