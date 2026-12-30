module

public import Proofs.Gains.Columns
import Mathlib.Tactic.Linarith

/-! The sum of columns on a path recovers its entire label. A mask
already accounting for that label omits only inactive edges. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i e : ℕ} {a : Trace B} {b : Board} {z y : Mask} {A : Label}

lemma sum_bit (b : Board) (h : A ∈ b.labels) :
    ∑ u ∈ b.actors, bit A u * (b.P u:ℤ) = (b.weight A:ℤ) := by
  simp only [bit,ite_mul,one_mul,zero_mul,←sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr (b.inside _ h)]
  simp [Board.weight,total]

namespace Coding
variable (c : Coding b a j)

lemma columns (p : Path a z) (u : Coord) : ∑ e ∈ z, c.col e u = bit (c.lab z) u := by
  have aux (i : ℕ) (h : i ≤ B) :
      ∑ e ∈ tail z i, c.col e u = bit (c.lab (tail z i)) u := by
    induction h using Nat.decreasingInduction with
    | self =>
      have t : tail z B = ∅ := by
        ext e
        simp only [mem_tail,notMem_empty,iff_false]
        exact fun t => (p.lt t.1).not_ge t.2
      rw [t,sum_empty,c.empty,bit_empty]
    | of_succ i _ ih =>
      by_cases h : i ∈ z
      · conv_lhs => rw [tail_succ h,sum_insert (by simp)]
        rw [ih,c.column p h];ring
      rwa [tail_same h]
  simpa [tail] using aux 0 (Nat.zero_le _)

def cost (e : ℕ) : ℤ := ∑ u ∈ b.actors, c.col e u * (b.P u:ℤ)

lemma cost_eq (p : Path a z) (h : e ∈ z) :
    c.cost e = (b.weight (c.lab (tail z e)):ℤ) - b.weight (c.lab (tail z (e+1))) := by
  unfold cost
  simp_rw [c.column p h,sub_mul,sum_sub_distrib]
  rw [sum_bit b (c.ok (p.tail e)),sum_bit b (c.ok (p.tail (e+1)))]

lemma cost_pos (p : Path a z) (h : e ∈ z) (t : c.Live e) : 0 < c.cost e := by
  rw [c.cost_eq p h]
  have := ((c.step p h).resolve_left fun x => (c.live p h).mp t x.1).1
  omega

lemma cost_nonneg (p : Path a z) (h : e ∈ z) : 0 ≤ c.cost e := by
  rw [c.cost_eq p h]
  rcases c.step p h with t|t
  · rw [t.1];omega
  omega

lemma cost_sum (p : Path a z) (l : ∀ u, ∑ e ∈ y, c.col e u = bit (c.lab z) u) :
    ∑ e ∈ y, c.cost e = b.weight (c.lab z) := by
  unfold cost
  rw [sum_comm]
  simp_rw [←sum_mul,l]
  exact sum_bit b (c.ok p)

lemma exhausted (p : Path a z) (sub : y ⊆ z)
    (l : ∀ u, ∑ e ∈ y, c.col e u = bit (c.lab z) u) :
    ∀ e ∈ z, c.Live e → e ∈ y := by
  intro e h t
  by_contra! ne
  have strict : ∑ i ∈ y, c.cost i < ∑ i ∈ z, c.cost i := by
    refine lt_of_lt_of_le ?_ (sum_le_sum_of_subset_of_nonneg
      (insert_subset h sub) (fun _ hx _ => c.cost_nonneg p hx))
    rw [sum_insert ne]
    exact lt_add_of_pos_left _ (c.cost_pos p h t)
  rw [c.cost_sum p l,c.cost_sum p (c.columns p)] at strict
  exact lt_irrefl _ strict

lemma no_live (p : Path a z) (l : c.lab z = ∅) (h : e ∈ z) : ¬ c.Live e := by
  intro t
  exact notMem_empty e (c.exhausted p (empty_subset _) (by simp [l]) _ h t)

lemma active_dist (p : Path a z) (sub : y ⊆ z)
    (l : ∀ e ∈ z, c.Live e → e ∈ y) :
    b.weight (c.lab z) ≤ dist a y + (B*2+1)*radius b.s := by
  have upper : dist a (z \ y) ≤ B*(2*radius b.s) := by
    have d : (z \ y).card ≤ B := (card_le_card ((sdiff_subset).trans p.sub)).trans_eq (card_range _)
    refine le_trans ?_ (Nat.mul_le_mul_right _ d)
    rw [←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨hz,hy⟩ := mem_sdiff.mp hi
    exact c.dead_short p hz (fun t => hy (l _ hz t))
  have eq : dist a (z \ y) + dist a y = dist a z := sum_sdiff sub
  have := (c.close p).2
  rw [add_mul,one_mul,mul_assoc]
  omega

end Coding
end ChainLengths.Gains
