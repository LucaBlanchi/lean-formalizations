module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Group.Torsion

@[expose] public noncomputable section

namespace FoxPolytopes

open Classical

variable {A H : Type} [Group A] [CommGroup H]

/-- Every gap is fresh in both orientations. -/
def Fresh (F : List A) (d : A) := d ≠ d⁻¹ ∧ d ∉ F ∧ d⁻¹ ∉ F

def extend (F : List A) (d : A) := d :: d⁻¹ :: F

lemma Fresh.distinct {d : A} {F : List A} (h : Fresh F d) (hF : F.Nodup) :
    (extend F d).Nodup := by
  simp [extend,hF,h.1,h.2.1,h.2.2]

def tailGaps (a z : A) : List (A × Bool) → List A
  | [] => [a⁻¹*z]
  | (x,_)::l => (a⁻¹*x)::tailGaps x z l

def oriented : List A → List A
  | [] => []
  | x::xs => x :: x⁻¹ :: oriented xs

def safe (F : List A) (g : List A) := (oriented g).Nodup ∧ (oriented g).Disjoint F

lemma safe.cons {F g : List A} {x : A} (hx : Fresh F x) (h : safe (extend F x) g) :
    safe F (x :: g) := by
  have hd := List.disjoint_left.mp h.2
  have hn : x ∉ oriented g := fun e => hd e (by simp [extend])
  have hi : x⁻¹ ∉ oriented g := fun e => hd e (by simp [extend])
  refine ⟨by simp [oriented,h.1,hx.1,hn,hi],List.disjoint_left.mpr ?_⟩
  intro t ht
  simp only [oriented,List.mem_cons] at ht
  rcases ht with rfl | rfl | ht
  · exact hx.2.1
  · exact hx.2.2
  exact fun e => hd ht (by simp [extend,e])

lemma safe.single {F : List A} {x : A} (hx : Fresh F x) : safe F [x] :=
  safe.cons hx ⟨by simp [oriented],by simp [oriented]⟩

lemma freshAvoid (F : List A) (g : ℕ → A) (hg : Function.Injective g) :
    {n | g n ∈ F ∨ (g n)⁻¹ ∈ F}.Finite :=
  (F.finite_toSet.preimage hg.injOn).union
    (F.finite_toSet.preimage (inv_injective.comp hg).injOn)

lemma avoid (F : List A) (g : ℕ → A) (hg : Function.Injective g)
    (ht : ∀ n, g n ≠ (g n)⁻¹) : ∃ n, Fresh F (g n) := by
  obtain ⟨n,_,hn⟩ := Set.infinite_univ.exists_notMem_finite (freshAvoid F g hg)
  exact ⟨n,ht n,fun e => hn (.inl e),fun e => hn (.inr e)⟩

lemma different [IsMulTorsionFree H] {π : A →* H} {a b : A} (h : π a ≠ π b) :
    a⁻¹*b ≠ (a⁻¹*b)⁻¹ := by
  intro e
  have he : π (a⁻¹*b)^2 = 1^2 := by
    have hh := congrArg (fun x => a⁻¹*b*x) e
    rw [sq,← map_mul,hh,mul_inv_cancel,map_one,one_pow]
  have h1 := IsMulTorsionFree.pow_left_injective (by decide : 2 ≠ 0) he
  rw [map_mul,map_inv,inv_mul_eq_one] at h1
  exact h h1

structure Lifts (π : A →* H) where
  onto : Function.Surjective π
  c : A
  invisible : π c = 1
  infinite : Function.Injective (fun n : ℕ => c^n)

namespace Lifts

variable {π : A →* H} (L : Lifts π)

def choices (a : A) (n : ℕ) := a * L.c^(n+1)

lemma projection (a : A) (n : ℕ) : π (L.choices a n) = π a := by
  simp [choices,L.invisible]

lemma inj (a : A) : Function.Injective (L.choices a) := by
  intro n m h
  exact Nat.succ.inj (L.infinite (mul_left_cancel h))

lemma different_same (a : A) (n : ℕ) : (L.choices a n)⁻¹ * a ≠ ((L.choices a n)⁻¹ * a)⁻¹ := by
  simp only [choices,mul_inv_rev,inv_mul_cancel_right,inv_inv]
  intro e
  have he : L.c ^ ((n+1)+(n+1)) = L.c ^ 0 := by
    rw [pow_add,pow_zero]
    exact (congrArg (· * L.c^(n+1)) e.symm).trans (inv_mul_cancel _)
  have := L.infinite he
  omega

end Lifts

end FoxPolytopes
