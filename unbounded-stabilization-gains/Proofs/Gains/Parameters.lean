module

public import Proofs.Gains.FactorBits
public import Proofs.Odd

/-! Products of separated factors satisfy the path hypotheses. One
extra ordinary step per factor suffices beyond their stable lengths. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {i s M : ℕ} {P : Coord → ℕ} {I : Finset ℕ} {A : Label}

def Separated (P : Coord → ℕ) (I : Finset ℕ) (s : ℕ) :=
  ∀ A ⊆ axes I, ∀ D ⊆ axes I, ∀ C ⊆ axes I, ∀ E ⊆ axes I,
    total P A + total P D ≤ total P C + total P E + 4*radius s →
    total P C + total P E ≤ total P A + total P D + 4*radius s →
    ∀ u, bit A u + bit D u = bit C u + bit E u

structure Parameters (P : Coord → ℕ) (I : Finset ℕ) (s M : ℕ) : Prop where
  lower : s+2 ≤ M
  size : 4*I.card ≤ s
  bounds : ∀ u ∈ axes I, M ≤ P u ∧ P u ≤ 10*M
  cone : ∀ i ∈ I, Cone P i
  sep : Separated P I s

lemma sums_pow (n : ℕ) : ∑ i ∈ range n, 2^i < 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ];omega

lemma Board.ceiling (b : Board) (h : b.s ≤ b.M) : b.n < 2^(b.m+1) := by
  have sub : b.labels.image b.place ⊆ range (b.m+1) := by
    intro e he
    obtain ⟨A,t,rfl⟩ := mem_image.mp he
    have le : b.bonus A ≤ b.weight A := by
      rcases A.eq_empty_or_nonempty with rfl|⟨u,p⟩
      · rw [b.base];omega
      exact (b.bound _ t).trans (h.trans ((b.bounds _ (b.inside A t p)).1.trans
        (single_le_sum (f:=b.P) (fun _ _ => Nat.zero_le _) p)))
    rw [mem_range,place]
    omega
  rw [b.expansion]
  have z := (sum_le_sum_of_subset_of_nonneg (f:=fun i => 2^i) sub
    (fun _ _ _ => Nat.zero_le _)).trans_lt (sums_pow _)
  rw [sum_image b.injective] at z
  exact z

lemma product_lengths (h : ∀ i ∈ I, Cone P i) :
    Reaches (num P I) (base P I + 5*I.card) ∧
    Reaches (2^delay P I * num P I) (base P I + 4*I.card + delay P I) := by
  induction I using Finset.induction_on with
  | empty => simp [base,num,delay];exact ⟨_,powers 0,rfl⟩
  | @insert i I l ih =>
    have g := h i (mem_insert_self _ _)
    obtain ⟨a,b⟩ := ih (fun _ m => h _ (mem_insert_of_mem m))
    have r : Reaches (value (param P i)) (bits (param P i) + 5) := first_chain _ _ _ _
    have t : Reaches (2^lag (param P i) * value (param P i))
        (bits (param P i) + lag (param P i) + 4) := second_chain _ _ _ _
    rw [g.bits_eq] at r
    rw [g.bits_eq,g.lag_eq] at t
    rw [num,prod_insert l,base,sum_insert l,delay,sum_insert l,card_insert_of_notMem l,pow_add]
    unfold base num at a b; unfold delay at b
    constructor
    · convert r.product a using 1;ring
    convert t.product b using 1 <;> ring

namespace Parameters
variable (h : Parameters P I s M)
include h

def board (h : Parameters P I s M) : Board where
  I := I
  actors := axes I
  incl := Subset.refl _
  R := 10
  P := P
  M := M
  m := base P I
  n := num P I
  s := s
  labels := all I
  bonus := bonus I
  positive := by have := h.lower;omega
  size := by have := h.size;omega
  bounds := h.bounds
  inside := fun _ a => (mem_all.mp a).1
  zero := zero_label _
  single := fun _ t => one_label t
  pair := fun _ t _ k d => pair_label t k d
  triple := fun _ t _ k _ l d f g => triple_label t k l d f g
  valid := fun _ a _ t _ k d => label_valid a t k d
  base := bonus_empty _
  unit := fun u _ => bonus_single _ u
  link := fun _ t _ _ d e => bonus_link t d e
  bound := fun A _ => (bonus_bound I A).trans (by have := h.size;omega)
  fits := (product_digits h.cone).1
  expansion := (product_digits h.cone).2
  sep := fun A a D d C c E e => h.sep A (mem_all.mp a).1 D (mem_all.mp d).1
    C (mem_all.mp c).1 E (mem_all.mp e).1

lemma shell : 2^base P I ≤ num P I ∧ num P I < 2^(base P I+1) :=
  ⟨h.board.leading,h.board.ceiling (show s ≤ M by have := h.lower;omega)⟩

lemma stable : stableLength (num P I) = base P I + 4*I.card := by
  have lo : base P I + 4*I.card ≤ stableLength (num P I) := by
    have f := h.board.minimum (show (axes I).card ≤ s by rw [card_axes];exact h.size)
    change base P I + (axes I).card ≤ stableLength (num P I) at f
    rwa [card_axes] at f
  have u := Nat.sInf_le (s:=Set.range (fun j => length (2^j*num P I)-j))
    (show length (2^delay P I*num P I)-delay P I ∈ _ from ⟨_,rfl⟩)
  change stableLength _ ≤ _ at u
  have := (product_lengths h.cone).2.le
  omega

lemma odd : Odd (num P I) := by
  apply Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
  intro i hi
  have q : 1 < P (i,0) := (show 1 < M by have := h.lower;omega).trans_le
    (h.bounds _ (mem_axes.mpr hi)).1
  let d := param P i
  have p : 0 < d.1 := by unfold d param;dsimp;omega
  have u := block_odd (x:=1) p odd_one
  rw [mul_one] at u
  exact block_odd (by omega : 0 < d.1+d.2.2.2) u

end Parameters
end ChainLengths.Gains
