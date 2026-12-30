module

public import Proofs.Geo.Faces

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {V : Type w} [AddCommGroup V] [Module R V]
  {n d q : ℕ}

theorem alt_sum_odd (k : ℕ) :
    ∑ i ∈ range (2*k+1), (-1:R)^i = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      pow_succ (-1:R) (2*k+1)]
    simp

theorem front_sum (a : X _⦋d⦌ → R) (ha : Closed R a) (x : X _⦋n+1⦌) :
    ∑ i ∈ range (d+1), (-1:R)^i * a (face i (front (d+1) x)) =
      (-1:R)^d * a (front d x) := by
  have h := ha (front (d+1) x)
  rw [sum_range_succ, face_last_front, pow_succ] at h
  simp only [smul_eq_mul, mul_neg, mul_one, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

theorem back_sum (b : X _⦋q⦌ → V) (hb : Closed R b) (x : X _⦋n+1⦌) (hq : q ≤ n) :
    ∑ i ∈ range (q+1), (-1:R)^i • b (face (i+1) (back (q+1) x)) = b (back q x) := by
  have h := hb (back (q+1) x)
  rw [sum_range_succ', face_zero_back x (by omega : q < n+1)] at h
  simp only [pow_succ, mul_neg, mul_one, neg_smul, sum_neg_distrib, pow_zero, one_smul,
    neg_add_eq_zero] at h
  exact h

/-- The gap between front and back has even positive length. In the boundary sum,
the outer two intervals collapse by the two cocycle conditions. The interior
contributes the opposite sign once. -/
theorem cancel_on_simplex (a : X _⦋d⦌ → R) (b : X _⦋q⦌ → V)
    (ha : Closed R a) (hb : Closed R b) (x : X _⦋n+1⦌)
    (k : ℕ) (h : n+1 = d + (2*k+2) + q) :
    (∑ i ∈ range (n+2), (-1:R)^i • (a (front d (face i x)) • b (back q (face i x)))) =
      (-1:R)^d • (a (front d x) • b (back q x)) := by
  let f := fun i => (-1:R)^i • (a (front d (face i x)) • b (back q (face i x)))
  let v := a (front d x) • b (back q x)
  have hl : ∑ i ∈ range (d+1), f i = (-1:R)^d • v := by
    unfold v
    rw [← mul_smul, ← front_sum a ha x, sum_smul]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    unfold f
    rw [front_face_le x (by omega : d ≤ n) (by omega : i ≤ d),
      back_face_lt x (by omega : q ≤ n) (by omega : i < n+1-q), mul_smul]
  have hc : ∑ i ∈ range (2*k+1), f (d+1+i) = -((-1:R)^d • v) := by
    calc
      _ = ∑ i ∈ range (2*k+1), ((-1:R)^(d+1) * (-1:R)^i) • v := by
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        unfold f v
        rw [front_face_gt x (by omega : d ≤ n) (by omega : d < d+1+i),
          back_face_lt x (by omega : q ≤ n) (by omega : d+1+i < n+1-q), pow_add]
      _ = _ := by
        rw [← sum_smul, ← mul_sum, alt_sum_odd, pow_succ]
        simp
  have hr : ∑ i ∈ range (q+1), f (d+1+(2*k+1)+i) = (-1:R)^d • v := by
    unfold v
    rw [← back_sum b hb x (by omega : q ≤ n), smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    have he : d+1+(2*k+1) = d + 2*(k+1) := by omega
    unfold f
    rw [front_face_gt x (by omega : d ≤ n) (by omega : d < d+1+(2*k+1)+i),
      back_face_ge x (by omega : q ≤ n) (by omega : n-q ≤ d+1+(2*k+1)+i),
      show d+1+(2*k+1)+i-(n-q) = i+1 by omega, pow_add, he, pow_add,
      Even.neg_one_pow (show Even (2*(k+1)) from even_two_mul _), mul_one, mul_smul,
      smul_comm ((-1:R)^i) (a (front d x))]
  change ∑ i ∈ range (n+2), f i = (-1:R)^d • v
  rw [show n+2 = d+1+(2*k+1)+(q+1) by omega, sum_range_add, sum_range_add, hl, hc, hr,
    add_neg_cancel, zero_add]

end CapVolume
