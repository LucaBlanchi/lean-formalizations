module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.WellFounded

@[expose] public noncomputable section

namespace TwoProfiles.Tests
open Classical Finset

variable {α β κ : Type}

lemma card_filter [Finite α] (p : α → Prop) [DecidablePred p] [Fintype α] :
    Nat.card {x : α // p x} = (univ.filter p).card := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma card_partition [Finite α] (f : α → κ) (s : Finset κ) :
    Nat.card {x : α // f x ∈ s} = ∑ i ∈ s, Nat.card {x : α // f x = i} := by
  let _ := Fintype.ofFinite α
  simp only [card_filter]
  exact (sum_card_fiberwise_eq_card_filter univ s f).symm

lemma card_sum [Finite α] [Fintype κ] (f : α → κ) :
    Nat.card α = ∑ i, Nat.card {x : α // f x = i} := by
  let _ := Fintype.ofFinite α
  simp only [card_filter]
  simpa using (sum_card_fiberwise_eq_card_filter univ univ f).symm

section
variable [PartialOrder κ] [Fintype κ]

def down (i : κ) := univ.filter (fun j => j ≤ i)
@[simp] lemma mem_down {i j : κ} : j ∈ down i ↔ j ≤ i := by simp [down]

lemma card_at_most [Finite α] (f : α → κ) (i : κ) :
    Nat.card {x : α // f x ≤ i} = ∑ j ∈ down i, Nat.card {x : α // f x = j} := by
  simpa only [mem_down] using card_partition f (down i)

theorem invert {M : Type*} [AddCommGroup M] (P : M → Prop)
    (zero : P 0) (add : ∀ {a b}, P a → P b → P (a+b))
    (sub : ∀ {a b}, P a → P b → P (a-b)) (f : κ → M)
    (h : ∀ i, P (∑ j ∈ down i, f j)) (i : κ) : P (f i) := by
  have sums (s : Finset κ) (e : ∀ j ∈ s, P (f j)) : P (∑ j ∈ s, f j) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | insert j s hj ih =>
      rw [sum_insert hj]
      exact add (e j (mem_insert_self ..)) (ih fun k h => e k (mem_insert_of_mem h))
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have q := h i
    rw [← add_sum_erase _ f (mem_down.mpr (le_refl i))] at q
    have e := sub q (sums ((down i).erase i) (fun j hj => ih j
      (lt_of_le_of_ne (mem_down.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1)))
    simpa only [add_sub_cancel_right] using e

lemma exact_counts [Finite α] [Finite β] (f : α → κ) (g : β → κ)
    (h : ∀ i, Nat.card {x // f x ≤ i} = Nat.card {y // g y ≤ i}) (i : κ) :
    Nat.card {x // f x = i} = Nat.card {y // g y = i} := by
  let d (j : κ) := (Nat.card {x // f x = j} : ℤ) - Nat.card {y // g y = j}
  have e (k) : (∑ j ∈ down k, d j) = 0 := by
    simp only [d,sum_sub_distrib,← Nat.cast_sum,← card_at_most,h k,sub_self]
  have z := invert (fun z : ℤ => z = 0) rfl (by simp +contextual)
    (by simp +contextual) d e i
  exact_mod_cast sub_eq_zero.mp z
end

end TwoProfiles.Tests
