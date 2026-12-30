module

public import Proofs.Bar
public import Mathlib.Data.Prod.Lex
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

namespace ProfiniteFibres.Euler
open Classical

abbrev Pt := WithBot ℚ
abbrev Line := ℤ ×ₗ Pt

def atPt (n : ℤ) (x : Pt) : Line := toLex (n,x)

def shift (m : ℤ) (x : Line) : Line := atPt (m+(ofLex x).1) (ofLex x).2

def w : ℤ → Pt → Line
  | n,none => atPt n ↑(0:ℚ)
  | n,some x => if x < 0 then atPt n ↑(-x⁻¹)
    else if x = 0 then atPt (n+1) ⊥ else atPt (n+1) ↑(-x⁻¹)

@[simp] lemma w_bot (n : ℤ) : w n ⊥ = atPt n ↑(0:ℚ) := rfl
@[simp] lemma w_coe (n : ℤ) (x : ℚ) : w n ↑x =
    if x < 0 then atPt n ↑(-x⁻¹) else if x = 0 then atPt (n+1) ⊥ else atPt (n+1) ↑(-x⁻¹) := rfl

def flip (x : Line) := w (ofLex x).1 (ofLex x).2

lemma minv {x y : ℚ} (h : x < y) (e : y < 0 ∨ 0 < x) : -x⁻¹ < -y⁻¹ := by
  apply neg_lt_neg
  rcases e with hy|hx
  · have hh := (inv_lt_inv₀ (neg_pos.mpr (h.trans hy)) (neg_pos.mpr hy)).mpr (neg_lt_neg h)
    simpa using hh
  exact (inv_lt_inv₀ (hx.trans h) hx).mpr h

lemma w_zero (n : ℤ) : w n ↑(0:ℚ) = atPt (n+1) ⊥ := by rw [w_coe,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
lemma w_neg (n : ℤ) {x : ℚ} (h : x < 0) : w n ↑x = atPt n ↑(-x⁻¹) := by
  rw [w_coe,ite_eq_left h]
lemma w_pos (n : ℤ) {x : ℚ} (h : 0 < x) : w n ↑x = atPt (n+1) ↑(-x⁻¹) := by
  rw [w_coe,ite_eq_right (not_lt.mpr h.le),ite_eq_right h.ne']

lemma flip_at (n : ℤ) (x : Pt) : flip (atPt n x) = w n x := rfl
lemma w_square (n : ℤ) (x : Pt) : flip (w n x) = atPt (n+1) x := by
  induction x using WithBot.recBotCoe with
  | bot => rw [w_bot,flip_at,w_zero]
  | coe x =>
    rcases lt_trichotomy x 0 with h|h|h
    · have hp : 0 < -x⁻¹ := by rw [← inv_neg]; exact inv_pos.mpr (neg_pos.mpr h)
      rw [w_neg n h,flip_at,w_pos n hp,inv_neg,inv_inv,neg_neg]
    · subst x; rw [w_zero,flip_at,w_bot]
    rw [w_pos n h,flip_at,w_neg _ (neg_neg_of_pos (inv_pos.mpr h)),inv_neg,inv_inv,neg_neg]

lemma flip_square (x : Line) : flip (flip x) = shift 1 x := by
  rw [show flip (flip x) = _ from w_square (ofLex x).1 (ofLex x).2]
  simp [shift,add_comm]

end ProfiniteFibres.Euler
