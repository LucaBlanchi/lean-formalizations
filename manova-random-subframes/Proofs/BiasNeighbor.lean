module

public import Proofs.BiasGood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
open scoped Fin.CommRing
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

variable {V : Type} [DecidableEq V] {j : ℕ} [NeZero j] {f : Fin j → V} {x y z : Fin j}

def turns (f : Fin j → V) (x : Fin j) := f (x-1) = f (x+1)

omit [NeZero j] in
theorem thin.two (h : thin f) (hxy : x ≠ y) (he : f x = f y) (hz : f z = f x) :
    z = x ∨ z = y := by
  by_contra! hh
  have hc : ({z,x,y} : Finset (Fin j)) ⊆ univ.filter (fun i => f i = f x) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [he,hz]
  have hh' := (card_le_card hc).trans (h (f x))
  simp [hh.1,hh.2,hxy] at hh'

theorem good.next (h : good f) (hn : ¬turns f x) :
    ∃ y, y ≠ x ∧ f y = f x ∧ (f (x+1) = f (y+1) ∨ f (x+1) = f (y-1)) := by
  obtain ⟨z,hz,hz'⟩ := h.2.2 x
  rcases hz' with ⟨he,hg⟩|⟨he,hg⟩
  · exact ⟨z,hz,he,Or.inl hg.symm⟩
  refine ⟨z+1,?_,hg,Or.inr (by rw [add_sub_cancel_right,he])⟩
  intro hh
  exact hn (by unfold turns;rw [←hh,add_sub_cancel_right];exact he.trans (by rw [hh]))

theorem good.prev (h : good f) (hn : ¬turns f x) :
    ∃ y, y ≠ x ∧ f y = f x ∧ (f (x-1) = f (y-1) ∨ f (x-1) = f (y+1)) := by
  obtain ⟨z,hz,hz'⟩ := h.2.2 (x-1)
  rw [sub_add_cancel] at hz'
  rcases hz' with ⟨he,hg⟩|⟨he,hg⟩
  · exact ⟨z+1,fun hh => hz (eq_sub_of_add_eq hh),hg,Or.inl (by rw [add_sub_cancel_right,he])⟩
  exact ⟨z,fun hh => hn (hg.symm.trans (by rw [hh])),he,Or.inr hg.symm⟩

theorem good.next_pair (h : good f) (hne : x ≠ y) (he : f x = f y) (hn : ¬turns f x) :
    f (x+1) = f (y+1) ∨ f (x+1) = f (y-1) := by
  obtain ⟨z,hz,hg,hh⟩ := h.next hn
  rwa [←(h.2.1.two hne he hg).resolve_left hz]

theorem good.prev_pair (h : good f) (hne : x ≠ y) (he : f x = f y) (hn : ¬turns f x) :
    f (x-1) = f (y-1) ∨ f (x-1) = f (y+1) := by
  obtain ⟨z,hz,hg,hh⟩ := h.prev hn
  rwa [←(h.2.1.two hne he hg).resolve_left hz]

theorem good.opposite (h : good f) (he : f x = f y) (hi : f (x-1) = f (y+1)) :
    f (x+1) = f (y-1) := by
  by_cases hne : x=y
  · subst y;exact hi.symm
  by_cases hn : turns f x
  · by_cases hm : turns f y
    · exact hn.symm.trans (hi.trans hm.symm)
    exact ((h.prev_pair (Ne.symm hne) he.symm hm).resolve_left
      (fun hh => hm (hh.trans hi))).symm
  exact (h.next_pair hne he hn).resolve_left (fun hh => hn (hi.trans hh.symm))

theorem good.parallel (h : good f) (he : f x = f y) (hi : f (x-1) = f (y-1)) :
    f (x+1) = f (y+1) := by
  by_cases hne : x=y
  · rw [hne]
  by_cases hn : turns f x
  · by_cases hm : turns f y
    · exact hn.symm.trans (hi.trans hm)
    exact ((h.next_pair (Ne.symm hne) he.symm hm).resolve_right
      (fun hh => hm (hi.symm.trans hh.symm))).symm
  exact (h.next_pair hne he hn).resolve_right (fun hh => hn (hi.trans hh.symm))

theorem good.mirror (h : good f) (he : f x = f y) (hi : f (x-1) = f (y+1))
    (i : Fin j) : f (x+i) = f (y-i) := by
  have hh (n : ℕ) : f (x+ (n:Fin j)) = f (y- (n:Fin j)) ∧ f (x+ (n:Fin j)-1) = f (y- (n:Fin j)+1) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,add_zero,sub_zero] using And.intro he hi
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc,←sub_sub,add_sub_cancel_right,sub_add_cancel]
      exact ⟨h.opposite ih.1 ih.2,ih.1⟩
  simpa using (hh i.val).1

theorem good.translate (h : good f) (he : f x = f y) (hi : f (x-1) = f (y-1))
    (i : Fin j) : f (x+i) = f (y+i) := by
  have hh (n : ℕ) : f (x+ (n:Fin j)) = f (y+ (n:Fin j)) ∧ f (x+ (n:Fin j)-1) = f (y+ (n:Fin j)-1) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,add_zero] using And.intro he hi
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc,←add_assoc y,add_sub_cancel_right,add_sub_cancel_right]
      exact ⟨h.parallel ih.1 ih.2,ih.1⟩
  simpa using (hh i.val).1


end Bias

end ManovaMoments
