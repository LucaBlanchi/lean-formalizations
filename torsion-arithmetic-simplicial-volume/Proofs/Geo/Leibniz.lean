module

public import Proofs.Geo.Cap

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {V : Type w} [AddCommGroup V] [Module R V]
  {m n d q : ℕ}

/-- Leibniz identity for the Alexander–Whitney pairing on cochains. -/
theorem leibniz (a : X _⦋d⦌ → R) (b : X _⦋q⦌ → V) (x : X _⦋n+1⦌) (h : d+q = n) :
    (∑ i ∈ range (n+2), (-1:R)^i • (a (front d (face i x)) • b (back q (face i x)))) =
      δ R a (front (d+1) x) • b (back q x) +
        (-1:R)^d • (a (front d x) • δ R b (back (q+1) x)) := by
  let f := fun i => (-1:R)^i • (a (front d (face i x)) • b (back q (face i x)))
  let v := (-1:R)^d • (a (front d x) • b (back q x))
  have hl : δ R a (front (d+1) x) • b (back q x) = ∑ i ∈ range (d+1), f i + -v := by
    unfold δ v
    rw [sum_range_succ, face_last_front, pow_succ, mul_neg, mul_one, add_smul, sum_smul,
      neg_smul, neg_smul, smul_assoc]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    unfold f
    rw [front_face_le x (by omega : d ≤ n) (by omega : i ≤ d),
      back_face_lt x (by omega : q ≤ n) (by omega : i < n+1-q), smul_assoc]
  have hr : (-1:R)^d • (a (front d x) • δ R b (back (q+1) x)) =
      ∑ i ∈ range (q+1), f (d+1+i) + v := by
    unfold δ v
    rw [sum_range_succ', face_zero_back x (by omega : q < n+1), pow_zero, one_smul,
        smul_add, smul_add, smul_sum, smul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold f
    rw [front_face_gt x (by omega : d ≤ n) (by omega : d < d+1+i),
      back_face_ge x (by omega : q ≤ n) (by omega : n-q ≤ d+1+i),
      show d+1+i-(n-q) = i+1 by omega, show d+1+i = d+(i+1) by omega, pow_add (-1:R) d, mul_smul,
      smul_comm ((-1:R)^(i+1)) (a (front d x))]
  change ∑ i ∈ range (n+2), f i = _
  rw [hl, hr, show n+2 = d+1+(q+1) by omega, sum_range_add, add_add_add_comm,
    neg_add_cancel, add_zero]

end
end CapVolume
