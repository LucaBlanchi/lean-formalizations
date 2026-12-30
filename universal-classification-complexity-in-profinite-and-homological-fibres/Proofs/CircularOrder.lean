module

public import Proofs.CircularLine

@[expose] public noncomputable section

namespace ProfiniteFibres.Euler
open Classical

lemma rise {n m : ℤ} {x y : Pt} (h : n < m) : atPt n x < atPt m y :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl h)
lemma within {n : ℤ} {x y : Pt} (h : x < y) : atPt n x < atPt n y :=
  Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,h⟩)

lemma lower (n : ℤ) (x : Pt) : w n ⊥ ≤ w n x := by
  induction x using WithBot.recBotCoe with
  | bot => exact le_rfl
  | coe x =>
    rw [w_bot]
    rcases lt_trichotomy x 0 with h|h|h
    · rw [w_neg n h]; apply le_of_lt; apply within
      rw [WithBot.coe_lt_coe,← inv_neg]; exact inv_pos.mpr (neg_pos.mpr h)
    · subst x; rw [w_zero]; exact (rise (by omega)).le
    rw [w_pos n h]; exact (rise (by omega)).le

lemma next {n m : ℤ} (h : n < m) (x : Pt) : w n x < w m ⊥ := by
  rw [w_bot]
  induction x using WithBot.recBotCoe with
  | bot => rw [w_bot]; exact rise h
  | coe x =>
    rcases lt_trichotomy x 0 with hx|hx|hx
    · rw [w_neg n hx]; exact rise h
    · subst x; rw [w_zero]
      rcases eq_or_lt_of_le (show n+1 ≤ m by omega) with e|e
      · rw [e]; exact within (WithBot.bot_lt_coe _)
      exact rise e
    rw [w_pos n hx]
    rcases eq_or_lt_of_le (show n+1 ≤ m by omega) with e|e
    · rw [e]; exact within (WithBot.coe_lt_coe.mpr (neg_neg_of_pos (inv_pos.mpr hx)))
    exact rise e

lemma ordered (n : ℤ) : StrictMono (w n) := by
  intro x y he
  induction y using WithBot.recBotCoe with
  | bot => exact (not_lt_of_ge bot_le he).elim
  | coe y =>
    induction x using WithBot.recBotCoe with
    | bot =>
      rw [w_bot]
      rcases lt_trichotomy y 0 with h|h|h
      · rw [w_neg n h]; apply within
        rw [WithBot.coe_lt_coe,← inv_neg]; exact inv_pos.mpr (neg_pos.mpr h)
      · subst y; rw [w_zero]; exact rise (by omega)
      rw [w_pos n h]; exact rise (by omega)
    | coe x =>
      rw [WithBot.coe_lt_coe] at he
      rcases lt_trichotomy y 0 with h|h|h
      · rw [w_neg n h,w_neg n (he.trans h)]
        exact within (WithBot.coe_lt_coe.mpr (minv he (.inl h)))
      · subst y; rw [w_zero,w_neg n he]; exact rise (by omega)
      rw [w_pos n h]
      rcases lt_trichotomy x 0 with hx|hx|hx
      · rw [w_neg n hx]; exact rise (by omega)
      · subst x; rw [w_zero]; exact within (WithBot.bot_lt_coe _)
      rw [w_pos n hx]
      exact within (WithBot.coe_lt_coe.mpr (minv he (.inr hx)))

lemma flip_strict : StrictMono flip := by
  intro x y h
  rw [Prod.Lex.lt_iff] at h
  unfold flip
  rcases h with h|⟨he,h⟩
  · exact (next h _).trans_le (lower _ _)
  rw [he]; exact ordered _ h

end ProfiniteFibres.Euler
