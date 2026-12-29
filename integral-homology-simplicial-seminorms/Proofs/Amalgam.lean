module

public import Mathlib.GroupTheory.PushoutI

@[expose] public section

namespace ZeroSeminorm.Diagonal.Amalgam

open Monoid.PushoutI
open Monoid.CoprodI (Word)

variable {G : Type} [Group G]

abbrev mid (P : Bool → Subgroup G) := P false ⊓ P true

/-- A nonempty alternating word whose first syllable has colour i. -/
inductive Start (P : Bool → Subgroup G) : Bool → G → Prop where
  | one {i : Bool} {x : G} : x ∈ P i → x ∉ mid P → Start P i x
  | more {i : Bool} {x y : G} : x ∈ P i → x ∉ mid P → Start P (!i) y → Start P i (x * y)

variable {P : Bool → Subgroup G} {x y : G} {i : Bool}

theorem mem_of_mid (i : Bool) (hx : x ∈ mid P) : x ∈ P i := by
  cases i
  exact hx.1
  exact hx.2

theorem Start.left (hy : Start P i y) (hx : x ∈ mid P) : Start P i (x*y) := by
  cases hy with
  | one h n => exact .one ((P i).mul_mem (mem_of_mid _ hx) h) (mt ((mid P).mul_mem_cancel_left hx).mp n)
  | more h n s =>
    rw [← mul_assoc]
    exact .more ((P i).mul_mem (mem_of_mid _ hx) h) (mt ((mid P).mul_mem_cancel_left hx).mp n) s

theorem Start.right (hy : Start P i y) (hx : x ∈ mid P) : Start P i (y*x) := by
  induction hy with
  | one h n => exact .one ((P _).mul_mem h (mem_of_mid _ hx)) (mt ((mid P).mul_mem_cancel_right hx).mp n)
  | more h n _ ih =>
    rw [mul_assoc]
    exact .more h n ih

def Normal (P : Bool → Subgroup G) (x : G) := x ∈ mid P ∨ ∃ i, Start P i x

theorem Normal.prefix (hy : Normal P y) (hx : x ∈ P i) : Normal P (x*y) := by
  by_cases hn : x ∈ mid P
  · rcases hy with h|⟨j,h⟩
    · exact .inl ((mid P).mul_mem hn h)
    · exact .inr ⟨j,h.left hn⟩
  rcases hy with h|⟨j,h⟩
  · exact .inr ⟨i,(Start.one hx hn).right h⟩
  by_cases hj : j = !i
  · subst j
    exact .inr ⟨i,.more hx hn h⟩
  have he : j = i := by cases i <;> cases j <;> simp_all
  subst j
  cases h with
  | one hb _ =>
    by_cases h : x*y ∈ mid P
    · exact .inl h
    · exact .inr ⟨i,.one ((P i).mul_mem hx hb) h⟩
  | @more _ b c hb _ sc =>
    rw [← mul_assoc]
    by_cases h : x*b ∈ mid P
    · exact .inr ⟨!i,sc.left h⟩
    · exact .inr ⟨i,.more ((P i).mul_mem hx hb) h sc⟩

structure FreePair (P : Bool → Subgroup G) : Prop where
  nontrivial : ∀ {i x}, Start P i x → x ∉ mid P
  full : ∀ x, Normal P x

section Pushout

variable {H : Type} [Group H] {F : Bool → Type} [∀ i, Group (F i)]
  {φ : ∀ i,H →* F i}

abbrev sides (φ : ∀ i,H →* F i) (i : Bool) : Subgroup (Monoid.PushoutI φ) :=
  (of (φ := φ) i).range

theorem to_word (hφ : ∀ i, Function.Injective (φ i)) {z : Monoid.PushoutI φ}
    (h : Start (sides φ) i z) :
    ∃ w : Word F, Reduced φ w ∧ w.fstIdx = some i ∧ ofCoprodI w.prod = z := by
  have aux {i : Bool} (a : F i) (hn : of (φ := φ) i a ∉ mid (sides φ))
      (w : Word F) (hr : Reduced φ w) (hi : w.fstIdx ≠ some i) :
      ∃ v : Word F, Reduced φ v ∧ v.fstIdx = some i ∧
        ofCoprodI v.prod = of (φ := φ) i a * ofCoprodI w.prod := by
    have ha : a ∉ (φ i).range := by
      rintro ⟨g,rfl⟩
      apply hn
      rw [show mid (sides φ) = (base φ).range from inf_of_range_eq_base_range hφ (by decide),
        of_apply_eq_base]
      exact ⟨_,rfl⟩
    have ha1 : a ≠ 1 := fun e => ha (e.symm ▸ (φ i).range.one_mem)
    refine ⟨Word.cons a w hi ha1,?_,Word.fstIdx_cons _ _ _ _,?_⟩
    · intro g hg
      change g ∈ (⟨i,a⟩ : Σ j,F j) :: w.toList at hg
      rcases List.mem_cons.mp hg with rfl|hg
      · exact ha
      · exact hr g hg
    · rw [Word.prod_cons,map_mul,ofCoprodI_of]
  induction h with
  | one hx hn =>
    rcases hx with ⟨a,rfl⟩
    simpa using aux a hn Word.empty (by simp [Reduced,Word.empty]) (by simp [Word.fstIdx,Word.empty])
  | more hx hn _ ih =>
    rcases hx with ⟨a,rfl⟩
    obtain ⟨w,hr,hi,he⟩ := ih
    rw [← he]
    exact aux a hn w hr (by simp [hi])

theorem pushout_free (hφ : ∀ i, Function.Injective (φ i)) : FreePair (sides φ) := by
  constructor
  · intro i z h hz
    obtain ⟨w,hr,hi,he⟩ := to_word hφ h
    rw [show mid (sides φ) = (base φ).range from inf_of_range_eq_base_range hφ (by decide),
      ← he] at hz
    rw [Reduced.eq_empty_of_mem_range hφ hr hz] at hi
    contradiction
  · have aux : ∀ z y, Normal (sides φ) y → Normal (sides φ) (z*y) := by
      intro z
      induction z using Monoid.PushoutI.induction_on with
      | of i g => exact fun _ hy => hy.prefix (i:=i) ⟨g,rfl⟩
      | base h => exact fun _ hy => hy.prefix (i:=false) ⟨φ false h,of_apply_eq_base φ _ _⟩
      | mul x y hx hy =>
        intro z hz
        rw [mul_assoc]
        exact hx _ (hy _ hz)
    exact fun z => by simpa using aux z 1 (.inl (mid (sides φ)).one_mem)

end Pushout

end ZeroSeminorm.Diagonal.Amalgam
