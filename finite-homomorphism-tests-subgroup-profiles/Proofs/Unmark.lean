module

public import Proofs.Fibres

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Finset Classical

variable {X Y A B : Type} [Finite X] [Finite Y] [Finite A] [Finite B]

omit [Finite B] in
lemma card_class [Fintype A] (u : X → A) (f : A → Set B) (k : Set B)
    (m : ℕ) (hm : ∀ a, f a = k → Nat.card {x // u x = a} = m) :
    Nat.card {x // f (u x) = k} = Nat.card {a // f a = k} * m := by
  let s := univ.filter (fun a => f a = k)
  have e := Tests.card_partition u s
  have he (a) : a ∈ s ↔ f a = k := by simp [s]
  simp only [he] at e
  rw [e,Tests.card_filter]
  exact (sum_congr rfl fun a ha => hm a ((he a).mp ha)).trans (by rw [sum_const,smul_eq_mul])

/-- Remove markings from a bijection when the same positive number of
markings is available throughout each equivalence class. -/
theorem unmark (u : X → A) (v : Y → B) (e : X ≃ Y) (r : A → B → Prop)
    (hu : Function.Surjective u) (hv : Function.Surjective v)
    (he : ∀ x, r (u x) (v (e x)))
    (rect : ∀ {a c b d}, r a b → r c b → r c d → r a d)
    (same : ∀ {a b}, r a b → Nat.card {x // u x = a} = Nat.card {y // v y = b}) :
    ∃ t : A ≃ B, ∀ a, r a (t a) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp hv
  let f (a : A) := {b | r a b}
  let l (b : B) := u (e.symm (s b))
  have hl (b) : r (l b) b := by
    simpa only [e.apply_symm_apply,hs b] using he (e.symm (s b))
  let g (b) := f (l b)
  have eq (a b) : f a = g b ↔ r a b := by
    constructor
    · intro h
      change b ∈ f a
      rw [h]
      exact hl b
    intro h
    exact Set.ext fun d => ⟨rect (hl b) h,rect h (hl b)⟩
  have aux (k : Set B) : Fintype.card {a // f a = k} = Fintype.card {b // g b = k} := by
    by_cases h : ∃ a, f a = k
    · obtain ⟨a,rfl⟩ := h
      obtain ⟨x,rfl⟩ := hu a
      let m := Nat.card {i // u i = u x}
      have pos : 0 < m := Nat.card_pos_iff.mpr ⟨⟨⟨x,rfl⟩⟩,inferInstance⟩
      have h1 (b : B) (h : g b = f (u x)) : Nat.card {y // v y = b} = m :=
        (same ((eq _ _).mp h.symm)).symm
      have h2 (a : A) (h : f a = f (u x)) : Nat.card {z // u z = a} = m := by
        have h' := (eq _ _).mpr (he x)
        exact (same ((eq _ _).mp (h.trans h'))).trans (h1 _ h'.symm)
      rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
      apply Nat.eq_of_mul_eq_mul_right pos
      rw [← card_class u f _ m h2,← card_class v g _ m h1]
      exact Nat.card_congr (e.subtypeEquiv fun i => by rw [← (eq _ _).mpr (he i)])
    · have h' (a : A) : f a ≠ k := fun he => h ⟨a,he⟩
      have h'' (b : B) : g b ≠ k := h' (l b)
      simp [h',h'']
  let t (k : Set B) := Fintype.equivOfCardEq (aux k)
  exact ⟨Equiv.ofFiberEquiv t, fun a => (eq a _).mp (t (f a) ⟨a,rfl⟩).property.symm⟩

end TwoProfiles.Siblings
