module

public import Proofs.Binary

@[expose] public section

open scoped Simplicial
open Finset

namespace JSJLocal

variable {X : SSet} {p r k : ℕ} [Fact p.Prime] {I : Type*}

theorem simultaneous {s : Finset I} {x : I → X _⦋width k+1⦌} {c : I → ZMod p}
    (hc : Cycle s c x) (Y : Fin r → X _⦋2⦌ → ℤ) (z : Fin r → X _⦋1⦌ → ZMod p)
    (hy : ∀ i, ∃ t : X _⦋1⦌ → ℤ, ∀ b, δ ℤ t b = p * Y i b)
    (hz : ∀ j, Closed (ZMod p) (z j)) (hr : 0 < r)
    (a : X _⦋2⦌ → ℤ) (ha : ∃ t : X _⦋1⦌ → ℤ, ∀ b, δ ℤ t b = p * a b)
    (hoff : ∀ i j, i ≠ j →
      ∑ u ∈ s, c u * form (red p a) (red p (Y i)) (z j) k (x u) = 0)
    (hon : ∀ i,
      ∑ u ∈ s, c u * form (red p a) (red p (Y i)) (z i) k (x u) ≠ 0) :
    p ^ (r * 2^k) < 2 ^ s.card := by
  classical
  induction k generalizing s c with
  | zero =>
    rw [pow_zero,mul_one]
    exact three_dimensional hc Y z hy hz hr hoff hon
  | succ k ih =>
    let b := fun u y => red p a y - δ (ZMod p) u y
    let B := fun u => s.filter (fun i => b u (front 2 (x i)) ≠ 0)
    have h (u : X _⦋1⦌ → ZMod p) : p ^ (r * 2^k) < 2 ^ (B u).card := by
      have hclosed := adjust_closed (closed_torsion ha) u
      have hcycle := cut_cycle (q := width k) hc hclosed
      have he (i j : Fin r) := cut_pair (q := width k+1) (u := u) hc
          (form_closed (closed_torsion ha) (closed_torsion (hy i)) (hz j) k)
          (b := b u) (a := red p a) (fun _ => rfl)
      refine ih hcycle ?_ ?_
      · exact fun i j hne => (he i j).trans (hoff i j hne)
      · exact fun i eq => hon i ((he i i).symm.trans eq)
    obtain ⟨u,v,huv⟩ := binary ha
    have hd : Disjoint (B u) (B v) := by
      apply disjoint_left.mpr
      intro i hi hj
      exact (huv (front 2 (x i))).elim (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have hb : (B u).card + (B v).card ≤ s.card := by
      rw [← card_union_of_disjoint hd]
      exact card_le_card (union_subset (filter_subset _ s) (filter_subset _ s))
    rw [pow_succ,← mul_assoc,mul_two,pow_add]
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (h u) (h v)) ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hb

end JSJLocal
