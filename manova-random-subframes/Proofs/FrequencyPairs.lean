module

public import Proofs.Greedy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {n : ℕ} [NeZero n]

/-- The nonzero frequencies strictly below the Nyquist frequency. -/
def positiveBand (n : ℕ) [NeZero n] : Finset (Fin n) :=
  univ.filter fun k => k < -k

/-- Add both signs of the selected frequencies, and the zero mode for odd rank. -/
def harmonics (m : ℕ) (T : Finset (Fin n)) :=
  (if m%2=1 then {0} else ∅ : Finset (Fin n)) ∪ (T ∪ T.image Neg.neg)

variable {T : Finset (Fin n)}

theorem positive_iff (i : Fin n) : i ∈ positiveBand n ↔ 0 < i.val ∧ 2*i.val < n := by
  simp only [positiveBand,mem_filter,mem_univ,true_and,Fin.lt_def,Fin.val_neg]
  split
  · subst i;simp
  rename_i h
  have ht : i.val ≠ 0 := fun h' => h (Fin.ext h')
  omega

theorem signs_disjoint (ht : T ⊆ positiveBand n) : Disjoint T (T.image Neg.neg) := by
  refine disjoint_left.mpr fun i hi hh => ?_
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
  have h1 := (mem_filter.mp (ht hi)).2
  have h2 := (mem_filter.mp (ht hj)).2
  rw [neg_neg] at h1
  exact lt_asymm h1 h2

theorem zero_disjoint (m : ℕ) (ht : T ⊆ positiveBand n) :
    Disjoint (if m%2=1 then {0} else ∅ : Finset (Fin n)) (T ∪ T.image Neg.neg) := by
  have h : (0:Fin n) ∉ T := fun h => by simpa using (positive_iff 0 |>.mp (ht h)).1
  split <;> simp [h]

theorem harmonics_card (m : ℕ) (ht : T ⊆ positiveBand n) :
    (harmonics m T).card = m%2 + 2*T.card := by
  rw [harmonics,card_union_of_disjoint (zero_disjoint m ht),
    card_union_of_disjoint (signs_disjoint ht),card_image_of_injective _ neg_injective]
  split <;> simp <;> omega

theorem harmonics_symm (m : ℕ) (T : Finset (Fin n)) (i : Fin n) :
    -i ∈ harmonics m T ↔ i ∈ harmonics m T := by
  simp only [harmonics,mem_union,mem_image,neg_eq_iff_eq_neg,exists_eq_right,neg_neg]
  split <;> simp [or_comm,or_assoc]

theorem harmonics_exceptions (m : ℕ) :
    (harmonics m (positiveBand n))ᶜ.card ≤ 2 := by
  let j : Fin n := ⟨n/2, by have := NeZero.pos n; omega⟩
  suffices (harmonics m (positiveBand n))ᶜ ⊆ ({0,j} : Finset (Fin n)) from
    (card_le_card this).trans card_le_two
  intro i hi
  have hi' := mem_compl.mp hi
  have h : i = -i := by
    rcases lt_trichotomy i (-i) with hl | he | hg
    · exact (hi' (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hl⟩)))).elim
    · exact he
    exact (hi' (mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨-i,mem_filter.mpr ⟨mem_univ _,by rwa [neg_neg]⟩,neg_neg _⟩)))).elim
  rw [mem_insert,mem_singleton]
  by_cases h0 : i=0
  · exact Or.inl h0
  right
  have he := congrArg Fin.val h
  rw [Fin.val_neg,ite_eq_right h0] at he
  apply Fin.ext
  change i.val=n/2
  omega

theorem band_size (m : ℕ) (hm : m < n) :
    m/2 ≤ (positiveBand n).card := by
  have h := harmonics_exceptions (n:=n) 0
  have ht := card_add_card_compl (harmonics 0 (positiveBand n))
  rw [Fintype.card_fin,harmonics_card 0 (Subset.refl _)] at ht
  omega

theorem harmonics_sum {α : Type} [AddCommMonoid α] (f : Fin n → α) (m : ℕ)
    (ht : T ⊆ positiveBand n) :
    ∑ k ∈ harmonics m T, f k =
      (if m%2=1 then f 0 else 0) + ∑ k ∈ T, (f k + f (-k)) := by
  rw [harmonics,sum_union (zero_disjoint m ht),sum_union (signs_disjoint ht),
    sum_image (neg_injective.injOn),sum_add_distrib]
  split <;> simp

end ManovaMoments
