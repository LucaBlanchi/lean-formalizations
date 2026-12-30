module

public import Proofs.Persistent.Padding
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

/-! The additional factors preserve the binary expansion and the
two product schedules. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {i s R M : ℕ} {u v w : Coord} {I : Finset ℕ} {A D E : Label} {P : Coord → ℕ}

def bins (P : Coord → ℕ) (E : Label) := ∏ u ∈ E, (2^P u+1)
def integer (P : Coord → ℕ) (I : Finset ℕ) (E : Label) := num P I * bins P E
def top (P : Coord → ℕ) (I : Finset ℕ) (E : Label) := base P I + total P E

lemma total_le (P : Coord → ℕ) (h : A ⊆ D) : total P A ≤ total P D :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

lemma total_insert (P : Coord → ℕ) (h : u ∉ E) :
    total P (insert u E) = P u + total P E := sum_insert h

lemma bin_digits (P : Coord → ℕ) (E : Label) :
    bins P E = ∑ A ∈ E.powerset, 2^(total P E - total P A) := by
  induction E using Finset.induction_on with
  | empty => simp [bins]
  | @insert u E h ih =>
    rw [show bins P (insert u E) = (2^P u+1)*bins P E from prod_insert h,
      ih,add_mul,one_mul,mul_sum,sum_powerset_insert h,total_insert _ h]
    congr 1
    · refine sum_congr rfl fun A ha => ?_
      rw [←pow_add,Nat.add_sub_assoc (total_le P (mem_powerset.mp ha))]
    refine sum_congr rfl fun A ha => ?_
    have e : u ∉ A := fun m => h (mem_powerset.mp ha m)
    rw [total_insert _ e,Nat.add_sub_add_left]

lemma bin_chain (P : Coord → ℕ) (E : Label) : Reaches (bins P E) (total P E + E.card) := by
  induction E using Finset.induction_on with
  | empty => simp [bins];exact ⟨_,powers 0,rfl⟩
  | @insert u E h ih =>
    have q : Reaches (2^P u+1) (P u+1) := by
      obtain ⟨b,hb,_,e⟩ := (powers (P u)).append le_rfl (Nat.zero_le _)
      exact ⟨b,hb,e⟩
    rw [show bins P (insert u E) = (2^P u+1)*bins P E from prod_insert h,
      total_insert _ h,card_insert_of_notMem h]
    convert q.product ih using 1;ring

lemma padded_chain (h : ∀ i ∈ I, Cone P i) (E : Label) :
    Reaches (2^delay P I * integer P I E) (top P I E + (4*I.card+E.card) + delay P I) := by
  rw [integer,top,←mul_assoc]
  convert (product_lengths h).2.product (bin_chain P E) using 1;ring

lemma padded_odd (h : ∀ u ∈ actors I E, 1 < P u) : Odd (integer P I E) := by
  refine Odd.mul ?_ ?_
  · apply Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    intro i hi
    have q := h (i,0) (mem_union_left _ (mem_axes.mpr hi))
    let d := param P i
    have p : 0 < d.1 := by unfold d param;dsimp;omega
    have u := block_odd (x:=1) p odd_one
    rw [mul_one] at u
    exact block_odd (by omega : 0 < d.1+d.2.2.2) u
  apply Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
  intro u hu
  simpa using block_odd (x:=1) (lt_trans (by decide : 0 < 1) (h u (mem_union_right _ hu))) odd_one

lemma Padding.digits (h : Padding I E) (g : ∀ i ∈ I, Cone P i) :
    (∀ A ∈ support I E, total P A ≤ top P I E + bonus I A) ∧
    integer P I E = ∑ A ∈ support I E, 2^(top P I E + bonus I A - total P A) := by
  obtain ⟨lo,eq⟩ := product_digits g
  have add (A D : Label) (m : (A,D) ∈ all I ×ˢ E.powerset) :
      total P (A ∪ D) = total P A + total P D ∧ bonus I (A ∪ D) = bonus I A ∧
      total P A ≤ base P I + bonus I A ∧ total P D ≤ total P E := by
    obtain ⟨p,q⟩ := mem_product.mp m
    have d := mem_powerset.mp q
    exact ⟨sum_union (Disjoint.mono (mem_all.mp p).1 d h.disjoint),
      h.bonus_union d _,lo _ p,total_le _ d⟩
  constructor
  · intro Z hZ
    obtain ⟨⟨A,D⟩,m,rfl⟩ := mem_image.mp hZ
    obtain ⟨x,y,z,t⟩ := add A D m
    change total P (A ∪ D) ≤ base P I + total P E + bonus I (A ∪ D)
    omega
  rw [integer,eq,bin_digits,support,sum_image h.inj,sum_product,sum_mul]
  refine sum_congr rfl fun A p => ?_
  rw [mul_sum]
  refine sum_congr rfl fun D q => ?_
  obtain ⟨x,y,z,t⟩ := add A D (mem_product.mpr ⟨p,q⟩)
  rw [←pow_add]
  congr 1
  unfold glue top;dsimp;omega

end ChainLengths.Gains
