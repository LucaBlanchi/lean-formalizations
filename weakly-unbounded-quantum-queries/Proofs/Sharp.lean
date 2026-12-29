module

public import Proofs.SpaceRatios
public import Proofs.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Squeezing the ratio between matching leading coefficients. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset Real Filter Topology
open scoped Classical

variable {d n D : ℕ} {P : Model (Fin n)}

theorem small_ratio {U Q : ℝ} (hd : 2 ≤ d) (hp : 1 ≤ U) (hq : 1 ≤ Q)
    (lo : (d:ℝ)^2*(d-2-6*logb 2 d) ≤ U) (up : Q ≤ 2*(d:ℝ)^2+14*d) :
    d/2 - 5 - 3*logb 2 d ≤ U/Q := by
  let t := (d:ℝ)/2 - 5 - 3*logb 2 d
  by_cases h : 0 ≤ t
  · rw [le_div_iff₀ (by linarith)]
    refine (mul_le_mul_of_nonneg_left up h).trans ?_
    have hl := logb_nonneg (by norm_num : (1:ℝ) < 2)
      (by exact_mod_cast (show 1 ≤ d by omega) : (1:ℝ) ≤ d)
    unfold t
    linarith only [lo,sq_nonneg (d:ℝ),Nat.cast_nonneg (α:=ℝ) d,mul_nonneg (Nat.cast_nonneg d) hl]
  exact (not_le.mp h).le.trans (div_nonneg (by linarith) (by linarith))

def spaceSpread (n : ℕ) := logb 2 n/2 - 9 - (9/2)*logb 2 (logb 2 n)

theorem pure_family (hn : padded 5 ≤ n) (h₁ : pureRegister (Fin n) ≤ P) (h₂ : P ≤ dimension D (Fin n)) :
    ∃ f : Cube (Fin n) → Bit, nonconstant f ∧ admits P f ∧
      spaceSpread n ≤ cost (parallel (Fin n)) f / cost P f := by
  obtain ⟨d,hd,hb,hl⟩ := padded_interpolate hn
  have hd' : 2 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  have hi : Fintype.card (Tables (d^2) × Cube (Fin d)) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_prod,table_card,vector_card,Fintype.card_fin];exact (sufficient hd').1.trans hb
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hi
  have he : 2^d ≤ n := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16*d^3)).trans hb
  have hc : (d:ℝ) ≤ logb 2 n := (log_two_pow d).ge.trans
    (logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast he))
  have hg := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hc
  let f := (dots (Fin d)).freeFn e
  have hf := (dots (Fin d)).free_nonconstant e
  obtain ⟨h,hh⟩ := register_upper hd' e (by rwa [Fintype.card_fin])
  have ha : admits P f := by
    obtain ⟨q,b,hq⟩ := h
    exact ⟨_,_,hq.incl h₁⟩
  have hu : cost P f ≤ cost (pureRegister (Fin n)) f :=
    lower_cost h fun _ _ hq => (hq.incl h₁).upper
  refine ⟨f,hf,ha,le_trans ?_ (small_ratio hd' (positive_cost hf (.inr rfl)) (admitted_pos h₂ hf ha)
    (free_lower hd' e) (hu.trans hh))⟩
  unfold spaceSpread
  linarith

theorem space_interval (hn : padded 5 ≤ n) (hd : 1 ≤ D)
    (h₁ : pureRegister (Fin n) ≤ P) (h₂ : P ≤ dimension D (Fin n)) :
    spaceSpread n ≤ comparison P ∧ comparison P ≤ 1 + logb 2 D/2 := by
  obtain ⟨f,hf,ha,hl⟩ := pure_family hn h₁ h₂
  unfold comparison
  rw [oneBatch_iff]
  let S := {z | ∃ g : Cube (Fin n) → Bit, nonconstant g ∧ (∃ q b, feasible P g q b) ∧
      z = cost (parallel (Fin n)) g / cost P g}
  have hub : ∀ z ∈ S, z ≤ 1 + logb 2 D/2 := by
    rintro z ⟨g,hg,h,rfl⟩
    exact (div_le_iff₀ (lt_of_lt_of_le one_pos (admitted_pos h₂ hg h))).mpr (restricted_bound h₂ hd hg h)
  have he : cost (parallel (Fin n)) f / cost P f ∈ S := ⟨f,hf,ha,rfl⟩
  exact ⟨hl.trans (le_csSup ⟨_,hub⟩ he),csSup_le ⟨_,he⟩ hub⟩

theorem spaceSpread_limit :
    Tendsto (fun n : ℕ => spaceSpread n/logb 2 n) atTop (𝓝 (1/2)) := by
  have t := (tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 1 one_ne_zero).comp logn_top
  simp only [Function.comp_def,pow_one,one_mul,add_zero] at t
  have eq (a : ℝ) : a/2/a=a/a/2 := div_right_comm _ _ _
  simpa only [spaceSpread,sub_div,eq,mul_div_assoc,mul_zero,sub_zero] using
    ((normalized.div_const 2).sub (logn_top.const_div_atTop 9)).sub (t.const_mul (9/2))

theorem space_limit {D : ℕ → ℕ} (hD : ∀ᶠ n in atTop, 2*n ≤ D n)
    (hl : Tendsto (fun n => logb 2 (D n)/logb 2 n) atTop (𝓝 1))
    (M : ∀ n : ℕ, Model (Fin n)) (lower : ∀ᶠ n in atTop, pureRegister (Fin n) ≤ M n)
    (upper : ∀ᶠ n in atTop, M n ≤ dimension (D n) (Fin n)) :
    Tendsto (fun n : ℕ => comparison (M n)/logb 2 n) atTop (𝓝 (1/2)) := by
  have hu : Tendsto (fun n : ℕ => (1 + logb 2 (D n)/2)/logb 2 n) atTop (𝓝 (1/2)) := by
    have eq (a b : ℝ) : a/2/b=a/b/2 := div_right_comm _ _ _
    simpa only [add_div,eq,zero_add] using (logn_top.const_div_atTop 1).add (hl.div_const 2)
  have hi : ∀ᶠ n in atTop,
      spaceSpread n/logb 2 n ≤ comparison (M n)/logb 2 n ∧
      comparison (M n)/logb 2 n ≤ (1+logb 2 (D n)/2)/logb 2 n := by
    filter_upwards [hD,lower,upper,eventually_ge_atTop (padded 5),eventually_ge_atTop 1,
      logn_top.eventually (eventually_gt_atTop 0)] with n hd he hf hn h1 hp
    obtain ⟨t,z⟩ := space_interval hn (by omega : 1 ≤ D n) he hf
    exact ⟨div_le_div_of_nonneg_right t hp.le,div_le_div_of_nonneg_right z hp.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' spaceSpread_limit hu
    (hi.mono fun _ h => h.1) (hi.mono fun _ h => h.2)

end WeakQueries
