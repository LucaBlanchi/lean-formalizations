module
public import Proofs.APRows
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]
open Box
variable {k N : ℕ} {L : Pattern (Fin k)}

def power (k : ℕ) := 2 + k + ∑ L : Pattern (Fin k), 4 * Fintype.card (Indices L)

theorem power_gt (k) : k+2 ≤ power k := by unfold power; omega
theorem power_row (L : Pattern (Fin k)) : 4 * Fintype.card (Indices L) < power k := by
  have t := single_le_sum (f:=fun A : Pattern (Fin k) => 4 * Fintype.card (Indices A))
    (fun _ _ => Nat.zero_le _) (mem_univ L)
  unfold power; omega

theorem small_error (W : ℕ) (C : ℝ) {a d : ℕ} (h : a < d)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ N : ℕ, R^d ≤ W*N → C*(R:ℝ)^a / N < ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C*W/ε)),
    eventually_ge_atTop 1] with R t r N hn
  have v : (1:ℝ) ≤ R := by exact_mod_cast r
  have q : (R:ℝ)^(a+1) ≤ (W:ℝ)*N := (pow_le_pow_right₀ v h).trans (by exact_mod_cast hn)
  have f : 0 < (R:ℝ) := by linarith
  have po := lt_of_lt_of_le (pow_pos f (a+1)) q
  have wp := pos_of_mul_pos_left po (by positivity)
  have np := pos_of_mul_pos_right po wp.le
  have k := mul_lt_mul_of_pos_left ((div_lt_iff₀ p).mp t) (pow_pos f a)
  rw [div_lt_iff₀ np]
  apply lt_of_mul_lt_mul_left _ wp.le
  calc
    _ = (R:ℝ)^a * (C*W) := by ring
    _ < (R:ℝ)^a * (R*ε) := k
    _ = (R:ℝ)^(a+1)*ε := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right q p.le).trans_eq (by ring)

def weights (w R b N k : ℕ) : Family (Fin k) (ZMod N) :=
  fun i x => weight (large w R) R (primorial w) b (AP.form (coeffs N k) i x)

theorem window (hk : 2 ≤ k) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ᶠ R : ℕ in atTop, ∀ (N : ℕ) [NeZero N], R^(power k) ≤ primorial w * N →
      ∀ b : ℕ, Stone.Near (weights w R b N k) ε := by
  have e : ∀ᶠ w : ℕ in atTop, ∀ L : Pattern (Fin k), ∀ P : Finset ℕ,
      (∀ i ∈ P, w < i) → (∏ i ∈ P, (1+loss i * 4^Fintype.card (Indices L)))-1 < ε/2 :=
    eventually_all.mpr fun _ => small_tail _ (half_pos p)
  filter_upwards [e,eventually_ge_atTop k] with w t hw
  have l : ∀ᶠ R : ℕ in atTop, ∀ L : Pattern (Fin k), ∀ N : ℕ, R^(power k) ≤ primorial w*N →
      constant (row L) * (R:ℝ)^(4*Fintype.card (Indices L))/N < ε/2 := by
    refine eventually_all.mpr fun L => small_error _ _ (power_row L) (half_pos p)
  filter_upwards [l,eventually_gt_atTop 0] with R u r N _ v b
  refine ⟨fun i x => weight_nn (largePrime _ _) r _ _ _,fun i => AP.test_face ?_,?_⟩
  · intro x z
    simp only [weights,AP.omit_coordinate]
  intro L h
  unfold weights
  rw [val_eq L (weight (large w R) R (primorial w) b)]
  refine (discrepancy (largePrime w R) r (neighbor hk N) (fun _ d => free hk h hw d) b).trans_lt ?_
  exact (add_lt_add (u L N v) (t L _ (fun _ g => large_lt g))).trans_eq (add_halves ε)

end SimplexRemoval.Sieve
