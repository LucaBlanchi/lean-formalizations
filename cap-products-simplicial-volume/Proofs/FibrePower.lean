module

public import Proofs.FibreDefs
public import Proofs.Bundle

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open CategoryTheory Module
namespace Tower

variable {Y : SSet.{u}} {N D s i j : ℕ}


theorem blocks_front (a : cocycles R X D) (x : X _⦋m⦌) (hj : j*D ≤ n) :
    blocks a j (front n x) = blocks a j x := by
  apply prod_congr rfl
  intro l hl
  have hc := (Nat.mul_le_mul_right D (mem_range.mp hl)).trans hj
  rw [Nat.succ_mul] at hc
  have he : segment D n (l*D) ≫ segment n m 0 = segment D m (l*D) := by
    ext k
    have hk : k.val < D+1 := k.isLt
    change min (0 + min (l*D + k.val) n) m = min (l*D + k.val) m
    omega
  unfold front
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp, he]

theorem blocks_succ (a : cocycles R X D) (j : ℕ) (x : X _⦋m⦌)
    (h : j*D+D=m) : blocks a (j+1) x = blocks a j x * a.val (back D x) := by
  rw [blocks,prod_range_succ,back,show m-D=j*D by omega]
  rfl

theorem blocks_closed (a : cocycles R X D) (j : ℕ) :
    Closed R (d:=j*D) (blocks a j) := by
  induction j with
  | zero =>
    rw [Nat.zero_mul]
    intro x
    simp [blocks,sum_range_succ]
  | succ j ih =>
    rw [Nat.succ_mul]
    obtain ⟨b,hb⟩ := cup_exists (⟨blocks a j,ih⟩ : cocycles R X (j*D)) a
    have he : b.val = blocks a (j+1) := by
      funext x
      rw [hb,blocks_succ a j x rfl]
      exact congrArg (· * _) (blocks_front a x le_rfl)
    rw [← he]
    exact b.property

def pow (a : cocycles R X D) (j : ℕ) : cocycles R X (j*D) :=
  ⟨_,blocks_closed a j⟩

theorem power_cup (a : cocycles R X D) (b : cocycles R X d) (j : ℕ)
    (h : j*D + d = n) :
    Closed R (d:=n) (fun x => blocks a j x * b.val (back d x)) := by
  subst n
  obtain ⟨u,hu⟩ := cup_exists (pow a j) b
  have he : u.val = fun x => blocks a j x * b.val (back d x) := by
    funext x
    rw [hu]
    exact congrArg (· * _) (blocks_front a x le_rfl)
  rw [← he]
  exact u.property

theorem power_cap (a : cocycles K X D) (c : Chains K X N) (b : cocycles K X d) (j : ℕ)
    (β : homology K (⊥ : X.Subcomplex) (N-j*D))
    (hβ : cap ⊥ c (j*D) (pow a j) = β.val) (h : j*D+d=n) (hn : n+q=N) :
    evalCap ⊥ c (⟨fun x => blocks a j x * b.val (back d x),power_cup a b j h⟩ : cocycles K X n) q = evalCap ⊥ (representative ⊥ β) b q := by
  subst n
  apply evalCap_assoc ⊥ c (pow a j) b _ _ β hβ hn
  intro x
  exact congrArg (· * _) (blocks_front a x le_rfl).symm

end Tower

end
end CapVolume
