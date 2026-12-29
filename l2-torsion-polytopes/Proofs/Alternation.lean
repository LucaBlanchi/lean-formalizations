module

public import Proofs.Markers

@[expose] public noncomputable section

namespace FoxPolytopes

open List

lemma exchange_pattern (b : Bool) (n : ℕ) :
    pattern b n ++ [b] = b :: pattern (!b) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pattern,ih]

lemma pattern_rotate (b : Bool) (n k : ℕ) :
    ∃ c, (pattern b n).rotate k = pattern c n := by
  induction k generalizing b with
  | zero => exact ⟨b,by simp⟩
  | succ k ih =>
    cases n with
    | zero => exact ⟨b,by simp [pattern]⟩
    | succ n =>
      have e : ((pattern b (n+1)).rotate 1) = pattern (!b) (n+1) := by
        simp [pattern,exchange_pattern]
      rw [Nat.add_comm k 1,← List.rotate_rotate,e]
      exact ih _

lemma pattern_reverse (b : Bool) (n : ℕ) :
    (pattern b n).reverse = pattern (!b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pattern,List.reverse_cons,List.reverse_cons,ih,exchange_pattern,
      List.cons_append,Bool.not_not,exchange_pattern]
    simp [pattern]

variable {A : Type} [Group A]

lemma colors_inverse (w : List (Syll A)) : (dual w).map color = (w.map color).reverse := by
  have he : (color ∘ (invert : Syll A → Syll A)) = color := by
    funext a; cases a <;> rfl
  simp [dual,he]

lemma color_pattern {l : List (A × Bool)} {w : List (Syll A)}
    (hw : occurs (cycle l) w) : ∃ b, w.map color = pattern b l.length := by
  rcases hw with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [List.map_rotate,colors_cycle]; exact pattern_rotate _ _ _
  · rw [List.map_rotate,colors_inverse,colors_cycle,pattern_reverse]; exact pattern_rotate _ _ _

lemma complete_syllable {l : List (A × Bool)} {s t u : Syll A} {w : List (Syll A)}
    (hw : occurs (cycle l) (s::t::u::w)) :
    (∃ a : A, t = Sum.inl a) ∨ ∃ a : A, u = Sum.inl a := by
  obtain ⟨b,hb⟩ := color_pattern hw
  cases t with
  | inl a => exact .inl ⟨_,rfl⟩
  | inr y =>
    cases u with
    | inl a => exact .inr ⟨_,rfl⟩
    | inr z =>
      cases h : l.length with
      | zero => simp [h,pattern] at hb
      | succ n => cases n <;> cases b <;> simp [h,pattern,color] at hb

lemma locate_cons {l : List (A × Bool)} {s s' t u : Syll A} {w w' : List (Syll A)}
    (hd : (oriented (gaps l)).Nodup)
    (hw : occurs (cycle l) (s::t::u::w)) (hw' : occurs (cycle l) (s'::t::u::w')) :
    s::t::u::w = s'::t::u::w' := by
  rcases complete_syllable hw with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · apply List.rotate_injective 1
    exact locate (all_marked hd) (hw.rotate 1) (hw'.rotate 1) a (by simp) (by simp)
  · apply List.rotate_injective 2
    exact locate (all_marked hd) (hw.rotate 2) (hw'.rotate 2) a (by simp) (by simp)

end FoxPolytopes
