module

public import Proofs.Disc.Clutching

/-! Finite open covers, their overlap depth and high-degree vanishing. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

inductive Patch : Set X → Prop
  | empty : Patch ∅
  | one {U : Set X} : IsOpen U → Contraction U → Patch U
  | join {U V : Set X} : Patch U → Patch V → Disjoint U V → Patch (U ∪ V)

inductive Depth : ℕ → Set X → Prop
  | empty (n : ℕ) : Depth n ∅
  | step {n : ℕ} {U V : Set X} :
      Depth (n+1) U → Patch V → Depth n (U ∩ V) → Depth (n+1) (U ∪ V)

lemma Patch.isOpen (h : Patch U) : IsOpen U := by
  induction h with
  | empty => exact isOpen_empty
  | one h _ => exact h
  | join _ _ _ l r => exact l.union r

lemma Depth.isOpen (h : Depth n U) : IsOpen U := by
  induction h with
  | empty => exact isOpen_empty
  | step _ v _ t _ => exact t.union v.isOpen

lemma empty_high (A X : Type) [CommRing A] [TopologicalSpace X] (n : ℕ) :
    High A (∅ : Set X) (n+1) := by
  intro c h _
  rw [no_chain h]
  exact fills_zero _

lemma Patch.high (h : Patch U) (A : Type) [CommRing A] (n : ℕ) : High A U (n+2) := by
  induction h with
  | empty => exact empty_high _ _ _
  | one _ g => exact g.high
  | join a b e x y =>
    refine cover_high (open_cover a.isOpen b.isOpen) x y ?_
    rw [Set.disjoint_iff_inter_eq_empty.mp e]
    exact empty_high _ _ _

lemma Depth.high (h : Depth n U) (A : Type) [CommRing A] (e : n < m) : High A U m := by
  induction h generalizing m with
  | empty =>
    cases m
    · omega
    exact empty_high _ _ _
  | step a b _ x y =>
    obtain ⟨i,rfl⟩ : ∃ i, m = i+2 := ⟨m-2,by omega⟩
    exact cover_high (open_cover a.isOpen b.isOpen) (x e) (b.high _ _) (y (by omega))

lemma depth_of_cover (s : Finset ι) (D : ι → Set X) (W : Set X)
    (h : ∀ t : Finset ι, t.Nonempty → t ⊆ s → Patch {x | x ∈ W ∧ ∀ i ∈ t, x ∈ D i}) :
    Depth s.card {x | x ∈ W ∧ ∃ i ∈ s, x ∈ D i} := by
  induction s using Finset.induction_on generalizing W with
  | empty => simp [Depth.empty]
  | insert i s e ih =>
    let U := {x | x ∈ W ∧ ∃ j ∈ s, x ∈ D j}
    let V := {x | x ∈ W ∧ x ∈ D i}
    have a : Depth (s.card+1) U := by
      have g := ih W fun t w v => h _ w (v.trans (subset_insert _ _))
      suffices ∀ {n : ℕ} {T : Set X}, Depth n T → Depth (n+1) T from this g
      intro n T v
      induction v with
      | empty => exact Depth.empty _
      | step _ p _ l r => exact l.step p r
    have b : Patch V := by
      simpa [V] using h {i} (singleton_nonempty _) (by simp)
    have c : Depth s.card (U ∩ V) := by
      rw [show U ∩ V = {x | x ∈ V ∧ ∃ j ∈ s, x ∈ D j} by
        ext x;simp [U,V];tauto]
      apply ih
      intro t _ u
      have q := h (insert i t) (insert_nonempty _ _) (insert_subset_insert i u)
      simpa [V,and_assoc] using q
    rw [card_insert_of_notMem e,show {x | x ∈ W ∧ ∃ j ∈ insert i s, x ∈ D j} = U ∪ V by
      ext x;simp only [U,V,Set.mem_ofPred,Set.mem_union,exists_mem_insert,and_or_left];exact or_comm]
    exact a.step b c

end CyclicBar.Geo
