module

public import Proofs.Amalgam

@[expose] public noncomputable section

namespace ProfiniteFibres.Surface
open Classical

open Monoid
variable {A D : Type} [Group A] [Group D]

abbrev seam (q : A) := zpowersHom A q
abbrev Joined (q : A) := Glue (seam q) (seam q)

def side (q : A) (i : Bool) : A →* Joined q :=
  if i then Glue.right (seam q) (seam q) else Glue.left (seam q) (seam q)

def glue (q : A) (p : Bool → A →* D) (h : p false q = p true q) : Joined q →* D :=
  Glue.lift (seam q) (seam q) (p false) (p true) (by apply MonoidHom.ext; intro t; simp [seam,h])

@[simp]
lemma glue_side (q : A) (p : Bool → A →* D) (h : p false q = p true q)
    (i : Bool) (x : A) : glue q p h (side q i x) = p i x := by
  cases i <;> simp only [glue,side,Bool.false_eq_true,↓reduceIte,Glue.lift,
    Glue.left,Glue.right] <;> rfl

lemma side_eq {q x : A} (h : x ∈ Subgroup.zpowers q) (i j : Bool) :
    side q i x = side q j x := by
  obtain ⟨k,rfl⟩ := h
  have he := Glue.identify (seam q) (seam q) (Multiplicative.ofAdd k)
  cases i <;> cases j <;> first | rfl | exact he | exact he.symm

inductive Chain (q : A) : Bool → Joined q → Prop
  | start (i : Bool) (a : A) (ha : a ∉ Subgroup.zpowers q) : Chain q i (side q i a)
  | more (i : Bool) (a : A) (ha : a ∉ Subgroup.zpowers q) {x : Joined q}
      (tail : Chain q (!i) x) : Chain q i (side q i a * x)

variable {q a : A} {i j : Bool} {x : Joined q}

def Normal (q : A) (x : Joined q) : Prop :=
  (∃ a ∈ Subgroup.zpowers q, side q false a = x) ∨ ∃ i, Chain q i x

lemma single (i : Bool) (a : A) : Normal q (side q i a) := by
  by_cases h : a ∈ Subgroup.zpowers q
  · exact .inl ⟨a,h,side_eq h _ _⟩
  exact .inr ⟨i,.start i a h⟩

lemma push_seam (h : a ∈ Subgroup.zpowers q) (c : Chain q j x) :
    Chain q j (side q i a * x) := by
  cases c with
  | start j b hb =>
    rw [side_eq h i j,← map_mul]
    exact .start _ _ (by rwa [Subgroup.mul_mem_cancel_left _ h])
  | more j b hb tail =>
    rw [side_eq h i j,← mul_assoc,← map_mul]
    exact .more _ _ (by rwa [Subgroup.mul_mem_cancel_left _ h]) tail

lemma push_opposite (a : A) (c : Chain q (!i) x) : Normal q (side q i a * x) := by
  by_cases h : a ∈ Subgroup.zpowers q
  · exact .inr ⟨_,push_seam h c⟩
  exact .inr ⟨_,.more _ _ h c⟩

lemma prepend (i : Bool) (a : A) (hx : Normal q x) : Normal q (side q i a * x) := by
  rcases hx with ⟨b,hb,rfl⟩|⟨j,hj⟩
  · rw [side_eq hb false i,← map_mul]; exact single i _
  by_cases h : i = j
  · subst j
    cases hj with
    | start => rw [← map_mul]; exact single i _
    | more _ _ _ tail => rw [← mul_assoc,← map_mul]; exact push_opposite _ tail
  · have hh : j = !i := by cases i <;> cases j <;> simp_all
    subst j; exact push_opposite _ hj

lemma normal (x : Joined q) : Normal q x := by
  suffices hh : ∀ y, Normal q y → Normal q (x*y) by
    simpa using hh 1 (.inl ⟨1,Subgroup.one_mem _,map_one _⟩)
  induction x using PushoutI.induction_on with
  | of i t =>
    intro y hy
    cases i
    · exact prepend false t hy
    · exact prepend true t hy
  | base z =>
    intro y hy
    rw [← PushoutI.of_apply_eq_base (diagram (seam q) (seam q)) false z]
    exact prepend false _ hy
  | mul x y hx hy =>
    intro z hz
    rw [mul_assoc]
    exact hx _ (hy _ hz)

end ProfiniteFibres.Surface
