module
public import Proofs.Bands.Link

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}
variable {k l r : Bool} {z z' : PushoutI φ} {t : I}
  {S S' : ∀ i, Word I (A i)} {T T' : Bool → List I}

inductive Phrase (φ : ∀ i, B →* A i) : Bool → Bool → Bool → PushoutI φ → Prop
  | stop (i l : Bool) (x : A i) : Phrase φ i i l (PushoutI.of i x)
  | next {i j l : Bool} (x : A i) {z : PushoutI φ}
      (h : l = true → x ∉ (φ i).range) (t : Phrase φ (!i) j true z) :
      Phrase φ i j l (PushoutI.of i x * z)

lemma Phrase.relax (h : Phrase φ i j l z) : Phrase φ i j false z := by
  cases h with
  | stop => exact .stop _ _ _
  | next a _ e => exact .next a (by simp) e

lemma Phrase.absorb (h : Phrase φ i j l z) (a : A i) :
    Phrase φ i j false (PushoutI.of i a * z) := by
  cases h with
  | stop => rw [← map_mul];exact .stop _ _ _
  | next b _ e => rw [← mul_assoc,← map_mul];exact .next _ (by simp) e

lemma Phrase.switch (h : Phrase φ (!i) j l z) (a : A i) :
    Phrase φ i j false (PushoutI.of i a * z) := by
  generalize he : (!i) = k at h
  cases h with
  | stop => subst_vars; exact .next _ (by simp) (.stop _ _ _)
  | @next k j _ b z' hb e =>
    subst k
    by_cases h : b ∈ (φ (!i)).range
    · obtain ⟨v,rfl⟩ := h
      rw [Bool.not_not] at e
      rw [PushoutI.of_apply_eq_base,←PushoutI.of_apply_eq_base (φ := φ) i,←mul_assoc,←map_mul]
      exact e.absorb _
    exact .next _ (by simp) (.next b (fun _ => h) e)

lemma Phrase.pre (h : Phrase φ i j l z) (k : Bool) (a : A k) :
    Phrase φ k j false (PushoutI.of k a * z) := by
  rcases show i = k ∨ i = (!k) from by cases i <;> cases k <;> simp with rfl|e
  · exact h.absorb _
  subst i;exact h.switch _

lemma phrase (φ : ∀ i, B →* A i) (i j : Bool) (g : PushoutI φ) : Phrase φ i j false g := by
  have H (g : PushoutI φ) : ∀ {k z}, Phrase φ k j false z →
      ∀ i, Phrase φ i j false (g*z) := by
    induction g using PushoutI.induction_on with
    | of k a =>
      intro m z h i
      simpa only [map_one,one_mul] using (h.pre k a).pre i 1
    | base b =>
      intro m z h i
      rw [← PushoutI.of_apply_eq_base (φ := φ) i]
      exact h.pre _ _
    | mul x y hx hy =>
      intro k z h i
      rw [mul_assoc]; exact hx (hy h k) _
  simpa only [map_one,mul_one] using H g (Phrase.stop j false 1) i

end DiagonalAmalgam.Bands
