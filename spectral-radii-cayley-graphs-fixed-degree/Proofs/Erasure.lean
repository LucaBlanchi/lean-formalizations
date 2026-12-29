module
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
open List
namespace SpectralRadii
variable {X G : Type*} [Group G]

/-- A reduction certificate in a graph product of involutions. -/
inductive Erases (R : X → X → Prop) : List X → Prop
  | empty : Erases R []
  | cancel (a b c : List X) (x : X) (h : ∀ y ∈ b, R x y)
      (rest : Erases R (a ++ b ++ c)) : Erases R (a ++ x :: (b ++ x :: c))

/-- If no newly commuting pair alternates, each cancellation remains valid
in the old group after evaluating its intervening word. Indeed, any offending
letter in the interior is absent outside. Killing all these letters defines a
second evaluation; cancellation in the shorter word identifies the two interior
products. -/
theorem erasure_transfer {R S : X → X → Prop} {w : List X}
    (h : Erases S w)
    (avoid : ∀ x y, S x y → ¬ R x y → ¬ ([x,y,x,y] <+ w ∨ [y,x,y,x] <+ w))
    (g : X → G) (inv : ∀ x, g x * g x = 1)
    (comm : ∀ x y, R x y → Commute (g x) (g y)) :
    (w.map g).prod = 1 := by
  classical
  induction h generalizing g with
  | empty => simp
  | cancel a b c x hb _ ih =>
    have sub : a ++ b ++ c <+ a ++ x :: (b ++ x :: c) := by
      rw [List.append_assoc]
      exact ((List.Sublist.refl a).append (((List.Sublist.refl b).append
        ((List.Sublist.refl c).cons x)).cons x))
    have no : ∀ u v, S u v → ¬ R u v → ¬ ([u,v,u,v] <+ a ++ b ++ c ∨
        [v,u,v,u] <+ a ++ b ++ c) := by
      intro u v huv hu h
      exact avoid u v huv hu (h.imp (fun t => t.trans sub) (fun t => t.trans sub))
    have base := ih no g inv comm
    let f := fun y => if y ∈ b ∧ ¬ R x y then (1 : G) else g y
    have fi (y) : f y * f y = 1 := by unfold f; split <;> simp [inv]
    have fc (y z) (hyz : R y z) : Commute (f y) (f z) := by
      unfold f
      split
      · exact Commute.one_left _
      split
      · exact Commute.one_right _
      exact comm _ _ hyz
    have alt := ih no f fi fc
    have ha : a.map f = a.map g := by
      apply List.map_congr_left
      intro y hy
      unfold f
      split
      · next h =>
          exfalso
          apply avoid x y (hb _ h.1) h.2
          right
          have ht := ((singleton_sublist.mpr h.1).append
            ((nil_sublist c).cons_cons x)).cons_cons x
          exact (singleton_sublist.mpr hy).append ht
      · rfl
    have hc : c.map f = c.map g := by
      apply List.map_congr_left
      intro y hy
      unfold f
      split
      · next h =>
          exfalso
          apply avoid x y (hb _ h.1) h.2
          left
          have ht := ((singleton_sublist.mpr h.1).append
            ((singleton_sublist.mpr hy).cons_cons x)).cons_cons x
          exact ht.trans (sublist_append_right _ _)
      · rfl
    simp only [map_append, prod_append, ha, hc] at alt
    simp only [map_append, prod_append] at base
    have same := mul_left_cancel (mul_right_cancel (base.trans alt.symm))
    have central : Commute (g x) (b.map g).prod := by
      rw [same]
      apply Commute.list_prod_right
      intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      unfold f
      split
      · exact Commute.one_right _
      · next h => exact comm x y (by by_contra hn; exact h ⟨hy,hn⟩)
    simp only [map_append,map_cons,prod_append,prod_cons]
    rw [← mul_assoc (g x), central.eq, mul_assoc (b.map g).prod, ← mul_assoc (g x),
        inv, one_mul, ← mul_assoc]
    exact base

theorem alternating_of_failure {R S : X → X → Prop} {w : List X}
    (h : Erases S w) (g : X → G) (inv : ∀ x, g x * g x = 1)
    (comm : ∀ x y, R x y → Commute (g x) (g y)) (fail : (w.map g).prod ≠ 1) :
    ∃ x y, S x y ∧ ¬ R x y ∧ ([x,y,x,y] <+ w ∨ [y,x,y,x] <+ w) := by
  by_contra! hno
  exact fail (erasure_transfer (R := R) h (fun x y hxy hne => by
    exact not_or.mpr (hno x y hxy hne)) g inv comm)

end SpectralRadii
