module

public import Proofs.Top.Cut

/-! Homological upper bounds for every nonempty intersection of affine charts. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

namespace Affine

variable {a j k : Idx n} {x : Space n} {S : Idx n → Set ℂ} {W : Set ℂ}

theorem region_top (L : Finset (Idx n)) (p : a ∉ L)
    (h : ∀ j ∈ L, S j = puncture) (g : ∀ j ∉ L, Star (S j)) :
    TopBound (region a S) L.card := by
  induction L using Finset.induction_on generalizing S with
  | empty => exact unpunctured a (fun j => g j (notMem_empty _))
  | @insert j L q ih =>
    have l : j ≠ a := by intro e;exact p (e ▸ mem_insert_self _ _)
    have f (W : Set ℂ) (w : Star W) : TopBound (branch a S j W) L.card := by
      apply ih (S:=Function.update S j W) (fun u => p (mem_insert_of_mem u))
      · intro k t
        have r : k ≠ j := by rintro rfl;exact q t
        rw [Function.update_of_ne r]
        exact h k (mem_insert_of_mem t)
      intro k t
      by_cases r : k=j
      · subst k;simpa
      rw [Function.update_of_ne r]
      exact g k (by simp [r,t])
    have u := h j (mem_insert_self _ _)
    rw [card_insert_of_notMem q,←split_branch l u]
    exact cover_top (branch_cover l u) (f _ above_star).high (f _ below_star).high
      ((seam l S).bound (f _ west_star))

def common (J : Finset (Idx n)) := {x | ∀ j ∈ J, x ∈ chart j}

lemma common_open (J : Finset (Idx n)) : IsOpen (common J) := by
  have e : common J = ⋂ j ∈ J, chart j := by ext x;simp [common]
  rw [e]
  exact J.finite_toSet.isOpen_biInter fun j _ => chart_open j

lemma common_top (a : Idx n) (J : Finset (Idx n)) (p : a ∉ J) :
    TopBound (common (insert a J)) J.card := by
  let S (j : Idx n) : Set ℂ := if j ∈ J then puncture else Set.univ
  have e : common (insert a J) = region a S := by
    ext x
    constructor
    · intro h
      have u := h a (mem_insert_self _ _)
      refine ⟨u,fun j _ => ?_⟩
      by_cases l : j ∈ J
      · rw [show S j = puncture from ite_eq_left l]
        exact (read_ne u j).mpr (h j (mem_insert_of_mem l))
      simp [S,l]
    intro h j hj
    rcases mem_insert.mp hj with rfl|t
    · exact h.1
    have r : j ≠ a := by rintro rfl;exact p t
    have q := h.2 j r
    rw [show S j = puncture from ite_eq_left t] at q
    exact (read_ne h.1 j).mp q
  rw [e]
  exact region_top J p (fun _ q => ite_eq_left q) (fun j q => by simpa [S,q] using star_univ)

end Affine

end CapVolume.Top
