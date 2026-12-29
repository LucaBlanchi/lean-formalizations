module

public import Proofs.Sort
import Mathlib.Tactic.Linarith

/-! A common polynomial replay for all marked powers in a joint chain. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Filter Finset

variable {a : ℕ → ℕ} {m : ℕ} {P : ℤ[X]}

lemma stage_bound (hp : P.Monic) (dp : 0 < P.natDegree) (pp : Pos P) (t : ℕ) :
    tower t ≤ input P t ∧ (input P t:ℤ) = P.eval (tower t:ℤ) := by
  have gt := tower_big t
  have le : (tower t:ℤ) ≤ P.eval (tower t:ℤ) := by
    rw [eval_eq_sum_range,sum_range_succ,hp.coeff_natDegree,one_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg
      fun i _ => mul_nonneg (pp i) (by positivity)))
    exact_mod_cast Nat.le_self_pow dp.ne' (tower t)
  exact ⟨by unfold input; omega,Int.toNat_of_nonneg (by omega)⟩

lemma stretch_size {b : ℕ → ℕ} {d c r h : ℕ} (hb : Chain b r) (hd : d ≤ c) (hc : c ≤ r)
    (gap : d+(r-c)+1 < h) {w : ℕ} (hw : w+3 ≤ h) :
    w + (high b d)^(2^(r-c)) < tower h := by
  have mh : (high b d)^(2^(r-c)) < tower (h-1) := by
    refine lt_of_le_of_lt ?_ (tower_strict (show d+(r-c) < h-1 by omega))
    rw [tower_add]
    exact Nat.pow_le_pow_left (hb.size (by omega)) _
  have hpw : w < tower (h-1) := (show w < h-1 by omega).trans_le (tower_strict.id_le _)
  have e : tower h = tower (h-1)^2 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ h),tower_add]
    rfl
  have ht := tower_big (h-1)
  rw [e]; nlinarith

end PolyPowers
