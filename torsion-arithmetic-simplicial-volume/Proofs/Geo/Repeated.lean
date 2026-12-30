module

public import Proofs.Geo.Degeneracy

/-! Tracking repeated vertices before and after the chosen degeneracy. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace External

open Degree Profile Spectrum Stable CategoryTheory
variable {Y : SSet.{u}} {Z : SSet.{v}}

variable {i j : ℕ} {a : ⦋m+1⦌ ⟶ ⦋n⦌}

lemma equal_skip (u : j ≤ m) (t : Repeats a j) : skip m j ≫ a = skip m (j+1) ≫ a := by
  ext r
  by_cases e : r.val = j
  · have f : skip m j r = vertex (m+1) (j+1) := by
      apply Fin.ext
      change (if r.val < j then r.val else r.val+1) = min (j+1) (m+1)
      split_ifs <;> omega
    have g : skip m (j+1) r = vertex (m+1) j := by
      apply Fin.ext
      change (if r.val < j+1 then r.val else r.val+1) = min j (m+1)
      split_ifs <;> omega
    change (a (skip m j r)).val = (a (skip m (j+1) r)).val
    rw [f,g]
    exact congrArg Fin.val t.symm
  have g : skip m j r = skip m (j+1) r := by
    apply Fin.ext
    change (if r.val < j then r.val else r.val+1) =
      if r.val < j+1 then r.val else r.val+1
    split_ifs <;> omega
  exact congrArg (fun i => (a i).val) g

lemma before_dup (l : k ≤ m) (v : i < k) :
    Repeats (skip (m+1) i ≫ dup (m+1) k ≫ a) (k-1) := by
  have g (t : ℕ) (u : k-1 ≤ t) (w : t ≤ k) :
      dup (m+1) k (skip (m+1) i (vertex (m+1) t)) = vertex (m+1) k := by
    apply Fin.ext
    let j := if min t (m+1) < i then min t (m+1) else min t (m+1)+1
    change min (if j ≤ k then j else j-1) (m+1) = min k (m+1)
    unfold j
    split_ifs <;> omega
  exact congrArg (fun x => a x)
    ((g (k-1) le_rfl (by omega)).trans (g (k-1+1) (by omega) (by omega)).symm)

lemma preceding (l : k ≤ m) (v : i < j) (u : j ≤ k) (t : Repeats a j) :
    Repeats (dup m k ≫ skip m i ≫ a) (j-1) := by
  have g (b : ℕ) (h : j-1 ≤ b) (w : b ≤ j) :
      skip m i (dup m k (vertex (m+1) b)) = vertex (m+1) (b+1) := by
    apply Fin.ext
    let y := min (if min b (m+1) ≤ k then min b (m+1) else min b (m+1)-1) m
    change (if y < i then y else y+1) = min (b+1) (m+1)
    unfold y
    split_ifs <;> omega
  unfold Repeats
  rw [show j-1+1 = j by omega]
  change a (skip _ _ (dup _ _ _)) = a (skip _ _ (dup _ _ _))
  rw [g (j-1) le_rfl (by omega),g j (by omega) le_rfl,show j-1+1=j by omega]
  exact t

lemma following (l : k ≤ m) (u : j < k) (v : j+1 < i) (t : Repeats a j) :
    Repeats (dup m k ≫ skip m i ≫ a) j := by
  have g (b : ℕ) (w : b ≤ j+1) :
      skip m i (dup m k (vertex (m+1) b)) = vertex (m+1) b := by
    apply Fin.ext
    let y := min (if min b (m+1) ≤ k then min b (m+1) else min b (m+1)-1) m
    change (if y < i then y else y+1) = min b (m+1)
    unfold y
    split_ifs <;> omega
  unfold Repeats
  change a (skip _ _ (dup _ _ _)) = a (skip _ _ (dup _ _ _))
  rw [g j (by omega),g (j+1) le_rfl]
  exact t

end External

end CapVolume
