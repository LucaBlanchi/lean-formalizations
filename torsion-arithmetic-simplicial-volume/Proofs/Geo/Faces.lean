module

public import Proofs.Geo.Definitions

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace CapVolume

universe u

variable {X : SSet.{u}} {n d q i : ℕ}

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

end CapVolume
