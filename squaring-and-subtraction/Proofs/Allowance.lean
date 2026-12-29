module

public import Proofs.Exceptions
public import Proofs.Deletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounded signed defect forces a bounded number of exceptional gates. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {a : ℕ → ℤ} {s t j k f : ℕ}


theorem enough (D : ℝ) :
    ∃ B : ℕ, ∀ {a : ℕ → ℤ} {t : ℕ}, Program a t → 1 < mag a t →
    (t:ℝ) - Real.logb 2 (lg (mag a t)) ≤ D → errors a t ≤ B := by
  let δ := (2:ℝ)^(-D)
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨B,hB⟩ := exists_nat_gt (8 / δ)
  refine ⟨B,?_⟩
  intro a t ha hn he
  have hc : δ ≤ mass (mag a) t := by
    refine le_trans (b:=lg (mag a t)/2^t) ?_ ?_
    · rw [←scale_log hn]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact div_le_div_of_nonneg_right (lg_mono (by omega) (le_high le_rfl)) (by positivity)
  have h := count ha hd hc le_rfl
  have hh := mass_mono ha (Nat.sub_le t 1) le_rfl
  have ht := (div_lt_iff₀ hd).mp hB
  have hb : (errors a t : ℝ) ≤ B := le_of_mul_le_mul_right (by linarith) hd
  exact_mod_cast hb

theorem signed_min {n : ℕ} (hn : 0<n) : SignedReaches n (tau n) := by
  have hx : ∃ t, SignedReaches n t := by
    obtain ⟨a,ha,he⟩ := minimal hn
    refine ⟨length n,fun i => (a i:ℤ),by simp [ha.1],by simp [he],?_⟩
    intro i hi
    obtain ⟨k,hk,l,hl,e⟩ := ha.2 i hi
    refine ⟨_,hk,_,hl,?_⟩
    rcases e with e|e <;> simp [e]
  rw [tau,dite_eq_left hx]
  exact Nat.find_spec hx

end AMC.Simulation
