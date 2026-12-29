module

public import Proofs.CrossDefs

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume


namespace Deck

universe u v
variable {X : SSet.{u}} {D : Type u} [Ring D] {V : Type v} [AddCommGroup V] [Module D V]
  {n d q : ℕ}

theorem front_sum (a : X _⦋d⦌ → D) (ha : Closed ℤ a) (x : X _⦋n+1⦌) :
    ∑ i ∈ range (d+1), (-1:ℤ)^i • a (face i (front (d+1) x)) =
      (-1:ℤ)^d • a (front d x) := by
  have h := ha (front (d+1) x)
  rw [sum_range_succ, face_last_front, pow_succ] at h
  simp only [mul_neg, mul_one, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

/-- The gap between front and back has even positive length. In the boundary sum,
the outer two intervals collapse by the two cocycle conditions. The interior
contributes the opposite sign once. -/
theorem cancel_on_simplex (a : X _⦋d⦌ → D) (b : X _⦋q⦌ → V)
    (ha : Closed ℤ a) (hb : Closed ℤ b) (x : X _⦋n+1⦌)
    (k : ℕ) (h : n+1 = d + (2*k+2) + q) :
    (∑ i ∈ range (n+2), (-1:ℤ)^i • (a (front d (face i x)) • b (back q (face i x)))) =
      (-1:ℤ)^d • (a (front d x) • b (back q x)) := by
  let f := fun i => (-1:ℤ)^i • (a (front d (face i x)) • b (back q (face i x)))
  let v := a (front d x) • b (back q x)
  have hl : ∑ i ∈ range (d+1), f i = (-1:ℤ)^d • v := by
    unfold v
    rw [← smul_assoc, ← front_sum a ha x, sum_smul]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    unfold f
    rw [front_face_le x (by omega : d ≤ n) (by omega : i ≤ d),
      back_face_lt x (by omega : q ≤ n) (by omega : i < n+1-q), smul_assoc]
  have hc : ∑ i ∈ range (2*k+1), f (d+1+i) = -((-1:ℤ)^d • v) := by
    calc
      _ = ∑ i ∈ range (2*k+1), ((-1:ℤ)^(d+1) * (-1:ℤ)^i) • v := by
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        unfold f v
        rw [front_face_gt x (by omega : d ≤ n) (by omega : d < d+1+i),
          back_face_lt x (by omega : q ≤ n) (by omega : d+1+i < n+1-q), pow_add]
      _ = _ := by
        rw [← sum_smul, ← mul_sum, alt_sum_odd, pow_succ]
        simp
  have hr : ∑ i ∈ range (q+1), f (d+1+(2*k+1)+i) = (-1:ℤ)^d • v := by
    unfold v
    rw [← back_sum b hb x (by omega : q ≤ n), smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    have he : d+1+(2*k+1) = d + 2*(k+1) := by omega
    unfold f
    rw [front_face_gt x (by omega : d ≤ n) (by omega : d < d+1+(2*k+1)+i),
      back_face_ge x (by omega : q ≤ n) (by omega : n-q ≤ d+1+(2*k+1)+i),
      show d+1+(2*k+1)+i-(n-q) = i+1 by omega, pow_add, he, pow_add,
      Even.neg_one_pow (show Even (2*(k+1)) from even_two_mul _), mul_one, mul_smul,
      smul_comm ((-1:ℤ)^i) (a (front d x))]
  change ∑ i ∈ range (n+2), f i = (-1:ℤ)^d • v
  rw [show n+2 = d+1+(2*k+1)+(q+1) by omega, sum_range_add, sum_range_add, hl, hc, hr,
    add_neg_cancel, zero_add]

/-- Leibniz identity for the Alexander–Whitney pairing on cochains. -/
theorem leibniz (a : X _⦋d⦌ → D) (b : X _⦋q⦌ → V) (x : X _⦋n+1⦌) (h : d+q = n) :
    (∑ i ∈ range (n+2), (-1:ℤ)^i • (a (front d (face i x)) • b (back q (face i x)))) =
      δ ℤ a (front (d+1) x) • b (back q x) +
        (-1:ℤ)^d • (a (front d x) • δ ℤ b (back (q+1) x)) := by
  let f := fun i => (-1:ℤ)^i • (a (front d (face i x)) • b (back q (face i x)))
  let v := (-1:ℤ)^d • (a (front d x) • b (back q x))
  have hl : δ ℤ a (front (d+1) x) • b (back q x) = ∑ i ∈ range (d+1), f i + -v := by
    unfold δ v
    rw [sum_range_succ, face_last_front, pow_succ, mul_neg, mul_one, add_smul, sum_smul,
      neg_smul, neg_smul, smul_assoc]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    unfold f
    rw [front_face_le x (by omega : d ≤ n) (by omega : i ≤ d),
      back_face_lt x (by omega : q ≤ n) (by omega : i < n+1-q), smul_assoc]
  have hr : (-1:ℤ)^d • (a (front d x) • δ ℤ b (back (q+1) x)) =
      ∑ i ∈ range (q+1), f (d+1+i) + v := by
    unfold δ v
    rw [sum_range_succ', face_zero_back x (by omega : q < n+1), pow_zero, one_smul,
        smul_add, smul_add, smul_sum, smul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold f
    rw [front_face_gt x (by omega : d ≤ n) (by omega : d < d+1+i),
      back_face_ge x (by omega : q ≤ n) (by omega : n-q ≤ d+1+i),
      show d+1+i-(n-q) = i+1 by omega, show d+1+i = d+(i+1) by omega, pow_add (-1:ℤ) d, mul_smul,
      smul_comm ((-1:ℤ)^(i+1)) (a (front d x))]
  change ∑ i ∈ range (n+2), f i = _
  rw [hl, hr, show n+2 = d+1+(q+1) by omega, sum_range_add, add_add_add_comm,
    neg_add_cancel, add_zero]

end Deck
end CapVolume
