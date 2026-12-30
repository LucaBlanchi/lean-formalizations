module

public import Proofs.Persistent.Binomials

/-! The length bounds for products with extra binary binomials. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {i s R M W : ℕ} {u v w : Coord} {I : Finset ℕ} {A D E : Label} {P : Coord → ℕ}

def Spread (P : Coord → ℕ) (U : Label) (W : ℕ) :=
  ∀ A ⊆ U, ∀ D ⊆ U, ∀ C ⊆ U, ∀ E ⊆ U,
    total P A + total P D ≤ total P C + total P E + W →
    total P C + total P E ≤ total P A + total P D + W →
    ∀ u, bit A u + bit D u = bit C u + bit E u

structure Padded (P : Coord → ℕ) (I : Finset ℕ) (E : Label) (s R M : ℕ) : Prop
    extends Padding I E where
  lower : s+2 ≤ M
  size : 4*I.card+E.card ≤ s
  bounds : ∀ u ∈ actors I E, M ≤ P u ∧ P u ≤ R*M
  cone : ∀ i ∈ I, Cone P i
  sep : Spread P (actors I E) (4*radius s)

namespace Padded
variable (h : Padded P I E s R M)
include h

def board (h : Padded P I E s R M) : Board where
  I := I
  actors := actors I E
  incl := subset_union_left
  R := R
  P := P
  M := M
  m := top P I E
  n := integer P I E
  s := s
  labels := support I E
  bonus := bonus I
  positive := by have := h.lower;omega
  size := by have := h.size;omega
  bounds := h.bounds
  inside := fun _ a => (h.member.mp a).1
  zero := h.member.mpr ⟨empty_subset _,by simp⟩
  single := fun _ t => h.single t
  pair := fun _ t _ k d => h.pair t k d
  triple := fun _ t _ k _ l d f g => h.triple t k l d f g
  valid := fun _ a _ t _ k d => h.valid a t k d
  base := bonus_empty _
  unit := fun u _ => bonus_single _ u
  link := fun u t v k d e =>
    bonus_link (mem_axes.mpr (h.unique t k d (by rintro rfl;unfold Adj at e;omega))) d e
  bound := fun A _ => (bonus_bound I A).trans (by have := h.size;omega)
  fits := (h.digits h.cone).1
  expansion := (h.digits h.cone).2
  sep := fun A a D d C c E e => h.sep A (h.member.mp a).1 D (h.member.mp d).1
    C (h.member.mp c).1 E (h.member.mp e).1

lemma shell : 2^top P I E ≤ integer P I E ∧ integer P I E < 2^(top P I E+1) :=
  ⟨h.board.leading,h.board.ceiling (show s ≤ M by have := h.lower;omega)⟩

lemma odd : Odd (integer P I E) :=
  padded_odd (fun _ z => lt_of_lt_of_le (by have := h.lower;omega) (h.bounds _ z).1)

lemma stable : stableLength (integer P I E) = top P I E + (4*I.card+E.card) := by
  have t := h.toPadding.size
  have f := h.board.minimum (show (actors I E).card ≤ s by rw [t];exact h.size)
  change top P I E + (actors I E).card ≤ stableLength (integer P I E) at f
  rw [t] at f
  have u := Nat.sInf_le (s:=Set.range (fun j => length (2^j*integer P I E)-j))
    (show length (2^delay P I*integer P I E)-delay P I ∈ _ from ⟨_,rfl⟩)
  change stableLength _ ≤ _ at u
  have := (padded_chain h.cone E).le
  omega

lemma earlier (a : I.Nonempty) :
    ∃ j < top P I E, length (2^j*integer P I E) = stableLength (integer P I E)+j := by
  have lt : delay P I < base P I := by
    refine sum_lt_sum_of_nonempty a ?_
    intro i hi
    have := h.cone _ hi
    unfold Cone at this
    unfold height;omega
  have low := Nat.sInf_le (s:=Set.range (fun j => length (2^j*integer P I E)-j))
    (show length (2^delay P I*integer P I E)-delay P I ∈ _ from ⟨_,rfl⟩)
  change stableLength _ ≤ _ at low
  have := (padded_chain h.cone E).le
  refine ⟨delay P I,lt.trans_le (Nat.le_add_right _ _),?_⟩
  rw [h.stable] at low ⊢
  unfold top at *
  omega

end Padded
end ChainLengths.Gains
