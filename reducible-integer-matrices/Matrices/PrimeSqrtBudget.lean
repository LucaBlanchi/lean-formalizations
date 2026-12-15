module

public import Matrices.PrimeBudget
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section


namespace Matrices
open Real Finset

theorem exists_prime_sqrt_budget (P : ℕ) (hP : 0 < P) {T : ℝ} (hT : 0 < T)
    (hlog : 16*log (2*(P:ℝ)) ≤ log T) :
    ∃ S : Finset ℕ, (∀ p∈S,Nat.Prime p ∧ P<p) ∧
      sqrt (log T/(4*log (2*(P:ℝ))))/2 ≤ (S.card:ℝ) ∧
      ((∏ p∈S,p : ℕ):ℝ) ≤ T^((1:ℝ)/4) := by
  have hL : 0 < log (2*(P:ℝ)) := log_pos (by exact_mod_cast (show 1 < 2*P by omega))
  let L := log (2*(P:ℝ))
  let x := sqrt (log T/(4*L))
  let s := ⌊x⌋₊
  have hL' : 0 < L := hL
  have hlog0 : 0 ≤ log T := le_trans (by positivity) hlog
  have hx0 : 0 ≤ x := sqrt_nonneg _
  have hratio : 0 ≤ log T/(4*L) := div_nonneg hlog0 (by positivity)
  have hx2 : 2 ≤ x := by
    apply (le_sqrt (by norm_num) hratio).mpr
    exact (le_div_iff₀ (by dsimp [L]; positivity)).mpr (by dsimp [L]; nlinarith)
  have hs : (s:ℝ) ≤ x := Nat.floor_le hx0
  have hl : x-1 < (s:ℝ) := by
    have h := Nat.lt_floor_add_one x
    dsimp [s]
    linarith
  have hs2 : (s:ℝ)^2*L ≤ log T/4 := by
    have he : x^2*L = log T/4 := by
      dsimp [x]
      rw [sq_sqrt hratio]
      field_simp [hL'.ne']
    have he' : (s:ℝ)^2 ≤ x^2 := sq_le_sq₀ (Nat.cast_nonneg _) hx0 |>.mpr hs
    exact (mul_le_mul_of_nonneg_right he' (by dsimp [L]; positivity)).trans_eq he
  obtain ⟨S,hS,hpr,hprod⟩ := exists_prime_power_budget P s hP hT (δ := (1:ℝ)/4)
    (by simpa [L,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hs2)
  refine ⟨S,hpr,?_,hprod⟩
  rw [hS]
  change x/2 ≤ (s:ℝ)
  linarith

end Matrices
