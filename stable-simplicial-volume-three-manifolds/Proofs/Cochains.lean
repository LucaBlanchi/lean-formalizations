module

public import Proofs.Simplices
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

open scoped Simplicial
open CategoryTheory Finset

namespace JSJLocal

noncomputable section

universe u v w
variable {X : SSet.{u}} {m n d q i : ℕ} {R : Type v} [CommRing R]
  {V : Type w} [AddCommGroup V] [Module R V]

theorem front_face_le (x : X _⦋n+1⦌) (hd : d ≤ n) (hi : i ≤ d) :
    front d (face i x) = face i (front (d+1) x) := by
  have he : segment d n 0 ≫ skip n i = skip d i ≫ segment (d+1) (n+1) 0 := by
    ext j
    change (if min (0 + j.val) n < i then min (0 + j.val) n else min (0 + j.val) n + 1) =
      min (0 + (if j.val < i then j.val else j.val + 1)) (n+1)
    split_ifs <;> omega
  unfold front face
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, he]

theorem front_face_gt (x : X _⦋n+1⦌) (hd : d ≤ n) (hi : d < i) :
    front d (face i x) = front d x := by
  have he : segment d n 0 ≫ skip n i = segment d (n+1) 0 := by
    ext j
    have hj : j.val < d+1 := j.isLt
    change (if min (0 + j.val) n < i then min (0 + j.val) n else min (0 + j.val) n + 1) =
      min (0 + j.val) (n+1)
    split_ifs <;> omega
  unfold front face
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp, he]

theorem back_face_ge (x : X _⦋n+1⦌) (hq : q ≤ n) (hi : n - q ≤ i) :
    back q (face i x) = face (i-(n-q)) (back (q+1) x) := by
  have he : segment q n (n-q) ≫ skip n i = skip q (i-(n-q)) ≫ segment (q+1) (n+1) (n+1-(q+1)) := by
    ext j
    have hj : j.val < q+1 := j.isLt
    change (if min (n-q + j.val) n < i then min (n-q + j.val) n else min (n-q + j.val) n + 1) =
      min (n+1-(q+1) + (if j.val < i-(n-q) then j.val else j.val + 1)) (n+1)
    split_ifs <;> omega
  unfold back face
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, he]

theorem back_face_lt (x : X _⦋n+1⦌) (hq : q ≤ n) (hi : i < n+1-q) :
    back q (face i x) = back q x := by
  have he : segment q n (n-q) ≫ skip n i = segment q (n+1) (n+1-q) := by
    ext j
    change (if min (n-q + j.val) n < i then min (n-q + j.val) n else min (n-q + j.val) n + 1) =
      min (n+1-q + j.val) (n+1)
    split_ifs <;> omega
  unfold back face
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp, he]

theorem face_last_front (x : X _⦋n⦌) :
    face (d+1) (front (d+1) x) = front d x := by
  have he : skip d (d+1) ≫ segment (d+1) n 0 = segment d n 0 := by
    ext j
    have hj : j.val < d+1 := j.isLt
    change min (0 + (if j.val < d+1 then j.val else j.val + 1)) n = min (0 + j.val) n
    split_ifs; omega
  unfold front face
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp, he]

theorem face_zero_back (x : X _⦋n⦌) (hq : q < n) :
    face 0 (back (q+1) x) = back q x := by
  have he : skip q 0 ≫ segment (q+1) n (n-(q+1)) = segment q n (n-q) := by
    ext j
    change min (n-(q+1) + (if j.val < 0 then j.val else j.val + 1)) n =
      min (n-q+j.val) n
    split_ifs <;> omega
  unfold back face
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp, he]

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

theorem face_face (x : X _⦋n+2⦌) (i j : ℕ) (h : i ≤ j) :
    face i (face (j+1) x) = face j (face i x) := by
  have he : skip n i ≫ skip (n+1) (j+1) = skip n j ≫ skip (n+1) i := by
    ext k
    let a := if k.val < i then k.val else k.val + 1
    let b := if k.val < j then k.val else k.val + 1
    change (if a < j+1 then a else a+1) = (if b < i then b else b+1)
    unfold a b
    split_ifs <;> omega
  unfold face
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, he]

theorem δ_closed (R : Type v) [CommRing R] {V : Type w} [AddCommGroup V] [Module R V]
    (a : X _⦋n⦌ → V) : Closed R (δ R a) := by
  intro x
  let f := fun p : ℕ × ℕ => (-1:R)^p.1 • (-1:R)^p.2 • a (face p.2 (face p.1 x))
  have neg (i j : ℕ) (h : i ≤ j) : f (i,j) + f (j+1,i) = 0 := by
    unfold f
    dsimp only
    rw [face_face x i j h, pow_succ, mul_neg, mul_one, neg_smul,
      smul_comm ((-1:R)^j) ((-1:R)^i), add_neg_cancel]
  unfold δ
  simp only [smul_sum]
  rw [← sum_product (range (n+3)) (range (n+2)) f]
  let swap := fun p : ℕ × ℕ => if p.1 ≤ p.2 then (p.2+1,p.1) else (p.2,p.1-1)
  refine sum_involution (fun p _ => swap p) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    dsimp only [swap]
    split
    · exact neg _ _ ‹_›
    · rw [add_comm]
      convert neg j (i-1) (by omega) using 2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
  · rintro ⟨i,j⟩ _ _
    dsimp only [swap]
    split <;> simp only [ne_eq, Prod.mk.injEq] <;> omega
  · rintro ⟨i,j⟩ h
    simp only [mem_product, mem_range] at h
    dsimp only [swap]
    split <;> simp only [mem_product, mem_range] <;> omega
  · rintro ⟨i,j⟩ _
    dsimp only [swap]
    split <;> dsimp only <;> split <;> apply Prod.ext <;> dsimp only <;> omega

theorem rounding (k a x y z : ℤ) (hk : 0 < k) (h : k*a = x-y+z) :
    a - (x/k - y/k + z/k) = 0 ∨ a - (x/k - y/k + z/k) = 1 := by
  let b := a - (x/k - y/k + z/k)
  have he : k*b = x%k - y%k + z%k := by
    unfold b
    rw [mul_sub, mul_add, mul_sub]
    have := Int.emod_add_mul_ediv x k
    have := Int.emod_add_mul_ediv y k
    have := Int.emod_add_mul_ediv z k
    omega
  have := Int.emod_nonneg x hk.ne'
  have := Int.emod_nonneg y hk.ne'
  have := Int.emod_nonneg z hk.ne'
  have := Int.emod_lt_of_pos x hk
  have := Int.emod_lt_of_pos y hk
  have := Int.emod_lt_of_pos z hk
  have hl : -1 < b := Int.lt_of_mul_lt_mul_left (by rw [mul_neg, mul_one, he]; omega) hk.le
  have hr : b < 2 := Int.lt_of_mul_lt_mul_left (by rw [mul_two, he]; omega) hk.le
  change b = 0 ∨ b = 1
  omega

theorem δ_two (u : X _⦋1⦌ → ℤ) (x : X _⦋2⦌) :
    δ ℤ u x = u (face 0 x) - u (face 1 x) + u (face 2 x) := by
  simp [δ, sum_range_succ, sub_eq_add_neg]

end
end JSJLocal
