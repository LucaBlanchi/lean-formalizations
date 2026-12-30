module

public import Proofs.Persistent.Identify
import Mathlib.Tactic.Ring

/-! Four coordinates per factor and one per extra binary binomial.
The sum on the two outside coordinates, plus the singletons, fixes
the shell after subtracting one unit per factor. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {U A D E : Label} {w k b s R M : ℕ} {I : Finset ℕ} {V P Q : Coord → ℕ}

def outer (I : Finset ℕ) : Label := I ×ˢ ({0,3} : Finset (Fin 4))
def rim (I : Finset ℕ) (E : Label) := outer I ∪ E

lemma outer_sub (I : Finset ℕ) : outer I ⊆ axes I :=
  fun _ hu => mem_axes.mpr (mem_product.mp hu).1

lemma rim_sub (I : Finset ℕ) (E : Label) : rim I E ⊆ actors I E :=
  union_subset_union (outer_sub _) (Subset.refl _)

lemma Padding.rim_eq (h : Padding I E) (g : ∀ i ∈ I, Cone P i) :
    total P (rim I E) = top P I E + I.card := by
  have t : total P (outer I) = base P I + I.card := by
    unfold total outer base
    rw [sum_product]
    have f : ∑ _ ∈ I, (1:ℕ) = I.card := by simp
    rw [←f,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := (g i hi).1
    simp [height]
    omega
  rw [rim,total,sum_union (Disjoint.mono_left (outer_sub _) h.disjoint)]
  change total P (outer I) + total P E = base P I + total P E + I.card
  rw [t];omega

def extra (k b : ℕ) : Label := (range b).image (fun i => (k+i,0))
def tiles (k b : ℕ) := actors (range k) (extra k b)
def ends (k b : ℕ) := rim (range k) (extra k b)
def pivot : Coord := (0,3)

lemma card_extra (k b : ℕ) : (extra k b).card = b := by
  rw [extra,card_image_of_injective,card_range]
  intro i j h
  simp at h;exact h

lemma padding_extra (k b : ℕ) : Padding (range k) (extra k b) := by
  constructor
  · rw [disjoint_left]
    intro u hu hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp at hu
  intro u hu v hv e
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  exact Prod.ext e rfl

lemma card_tiles (k b : ℕ) : (tiles k b).card = 4*k+b := by
  rw [tiles,(padding_extra _ _).size,card_range,card_extra]

lemma tiles_in (k : ℕ) (g : b ≤ 3) : tiles k b ⊆ axes (range (k+3)) := by
  intro u hu
  apply mem_axes.mpr
  rw [mem_range]
  rcases mem_union.mp hu with t|t
  · have := mem_range.mp (mem_axes.mp t)
    omega
  obtain ⟨i,h,rfl⟩ := mem_image.mp t
  have := mem_range.mp h
  dsimp;omega

lemma pivot_in (p : 0 < k) (b : ℕ) : pivot ∈ ends k b := by
  simp [ends,rim,pivot,outer,p]

lemma pivot_tile (p : 0 < k) (b : ℕ) : pivot ∈ tiles k b := rim_sub _ _ (pivot_in p b)

end ChainLengths.Gains
