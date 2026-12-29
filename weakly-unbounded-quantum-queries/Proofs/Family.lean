module

public import Proofs.Adaptive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simultaneous separation at finite n, with unused bits allowed. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset Real
open scoped Classical

variable {V A : Type} [AddCommGroup V] {L : Form V} {f : Cube A → Bit} {m d n : ℕ}

theorem Flat.nonconstant [Nontrivial V] (F : Flat L f) : nonconstant f := by
  obtain ⟨a,ha⟩ : ∃ a, F.perm a ≠ 0 := by
    by_contra! h
    obtain ⟨a,ha⟩ := exists_ne (0:V)
    exact ha (F.inj ((h _).trans (h _).symm))
  obtain ⟨b,hb⟩ := L.dual _ ha
  refine ⟨F.input a 0,F.input a b,?_⟩
  rw [F.answer,F.answer,L.zero',hb]
  exact fun e => zero_ne_one (add_left_cancel e)

theorem table_card (m : ℕ) : Fintype.card (Tables m) = 4*m := by
  simp [Tables,Blocks]
  ring

theorem block_card (m : ℕ) : Fintype.card (Blocks m) = 2*m := by
  simp [Blocks]

theorem vector_card (d : ℕ) : Fintype.card (Cube (Fin d)) = 2^d := by simp

theorem log_two_pow (i : ℕ) : logb 2 ((2:ℝ)^i) = i := by
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

theorem log_small (d : ℕ) (hd : 1 ≤ d) : logb 2 d ≤ d := by
  refine le_trans ?_ (log_two_pow d).le
  exact logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le)

theorem overhead (hd : 2 ≤ d) :
    logb 2 (1/probability (Tables (d^2)) (Cube (Fin d))) ≤ 8*d := by
  rw [probability,one_div_one_div,Fintype.card_prod,table_card,Fintype.card_prod,vector_card]
  push_cast
  have lg : logb 2 4 = 2 := by simpa only [show (2:ℝ)^2=4 by norm_num,Nat.cast_ofNat] using log_two_pow 2
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    logb_pow 2 (d:ℝ),log_two_pow,lg]
  push_cast
  have hl : (2:ℝ) ≤ d := by exact_mod_cast hd
  linarith [log_small d (by omega)]

def bits (d : ℕ) := 4*d^2*2^d

theorem family (hd : 2 ≤ d) (hn : bits d ≤ n) :
    ∃ f : Cube (Fin n) → Bit, nonconstant f ∧
      2*(d:ℝ)^2*d ≤ cost (classical (Fin n)) f ∧
      cost (adaptive (Fin n)) f ≤ 2*(d:ℝ)^2+9*d ∧
      cost (parallel (Fin n)) f ≤ 4*(d:ℝ)^2+8*d := by
  have : NeZero d := ⟨by omega⟩
  have hi : Fintype.card (Tables (d^2) × Cube (Fin d)) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_prod,table_card,vector_card,Fintype.card_fin];exact hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hi
  let L := dots (Fin d)
  let f := L.exampleFn e
  have h := L.flatExample e
  have hm : 3 ≤ 2*d^2 := by nlinarith
  refine ⟨f,h.nonconstant,?_,?_,?_⟩
  · have lower := h.lower
    rw [Fintype.card_fun,block_card,vector_card,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      logb_pow,log_two_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at lower
    exact lower
  · refine (L.adaptive_tables (Form.blockEntry e) hm).upper.trans ?_
    have hp := probability_range (I:=Tables (d^2)) (V:=Cube (Fin d))
    unfold budget
    rw [show ∀ x y : ℝ, 1/(x*(1/y)) = 1/x*y from fun x y => by
      rw [← div_eq_mul_one_div,div_div_eq_mul_div];ring]
    rw [logb_mul (one_div_ne_zero hp.1.ne') (by positivity),log_root (by positivity),
      vector_card,Nat.cast_pow,Nat.cast_ofNat,log_two_pow]
    push_cast
    linarith [overhead hd,Nat.cast_nonneg (α:=ℝ) d]
  refine (L.parallel_tables (Form.blockEntry e) L.score
    (by rw [table_card];omega)).upper.trans ?_
  rw [budget,table_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact add_le_add_right (overhead hd) _

end WeakQueries
