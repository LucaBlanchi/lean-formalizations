module

public import Proofs.Geo.DegStep

/-! Every cocycle admits a normalized representative modulo coboundaries. -/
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

lemma earlier {f : X _⦋m+1⦌ → R} (p : prior f k)
    (l : k ≤ m) (x : X _⦋n⦌) (a : ⦋m+1⦌ ⟶ ⦋n⦌)
    {j : ℕ} (u : j < k) (t : Repeats a j) :
    δ R (insertPair f k) (act x a) = 0 := by
  let B (i : ℕ) := (-1:R)^i * f (act x (dup m k ≫ skip m i ≫ a))
  have g : δ R (insertPair f k) (act x a) = ∑ i ∈ range (m+2), B i := by
    refine sum_congr rfl fun i _ => ?_
    erw [act_face x (d:=m) a,insertPair,act_twice]
    rfl
  rw [g,←add_sum_erase _ _ (mem_range.mpr (by omega : j < m+2)),
    sum_eq_single_of_mem (j+1) (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩)]
  · unfold B
    rw [equal_skip (by omega) t,pow_succ,mul_neg_one,neg_mul,add_neg_cancel]
  intro i h v
  have b := (mem_erase.mp h).1
  unfold B
  by_cases q : i < j
  · rw [p _ x _ _ (by omega : j-1 < k) (preceding l q u.le t),mul_zero]
  rw [p _ x _ _ u (following l u (by omega) t),mul_zero]

lemma normalize_to (f : X _⦋m+1⦌ → R) (c : Closed R f) (k : ℕ) (h : k ≤ m+1) :
    ∃ g, Closed R g ∧ prior g k ∧ f-g ∈ exacts R X (m+1) := by
  induction k with
  | zero => exact ⟨f,c,fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim,by simp⟩
  | succ k ih =>
    obtain ⟨g,b,q,t⟩ := ih (by omega)
    let w := (-1:R)^k • δ R (insertPair g k)
    have j : w ∈ exacts R X (m+1) := Submodule.smul_mem _ _ (show
        δ R (insertPair g k) ∈ exacts R X (m+1) from ⟨_,rfl⟩)
    refine ⟨g-w,(cocycles R X _).sub_mem b (exacts_le _ _ _ j),?_,?_⟩
    · intro n x a i e r
      change g (act x a) - (-1:R)^k * δ R (insertPair g k) (act x a) = 0
      rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl|u
      · rw [correction b q (by omega) x a r,←mul_assoc,←mul_pow]
        simp
      rw [earlier q (by omega) x a u r,q _ _ _ _ u r,mul_zero,sub_zero]
    rw [sub_sub_eq_add_sub,add_sub_right_comm]
    exact Submodule.add_mem _ t j

lemma normalized_form (f : X _⦋m⦌ → R) (c : Closed R f) :
    ∃ g, Closed R g ∧ Normal g ∧ f-g ∈ exacts R X m := by
  cases m with
  | zero =>
    refine ⟨f,c,?_,by simp⟩
    intro n x a h s t l
    exact (l.ne (@Subsingleton.elim (Fin 1) inferInstance _ _)).elim
  | succ m =>
    obtain ⟨g,b,q,t⟩ := normalize_to f c _ le_rfl
    refine ⟨g,b,?_,t⟩
    intro n x a h
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine lt_of_le_of_ne (a.toOrderHom.monotone (Fin.castSucc_le_succ i)) ?_
    intro e
    apply h
    apply q _ _ a i.val i.isLt
    unfold Repeats
    rw [show vertex (m+1) i.val = i.castSucc by
      apply Fin.ext; change min i.val (m+1) = i.val;omega,
      show vertex (m+1) (i.val+1) = i.succ by
      apply Fin.ext; change min (i.val+1) (m+1) = i.val+1;omega]
    exact e

end External

end CapVolume
