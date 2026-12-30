module

public import Proofs.GaugeTensor
public import Proofs.GaugeTriple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A one-site bound for a tested collection of ports lifts without changing
the constant, including when a different site is addressed at every query. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers
open scoped Classical
variable {X Y Z I J : Type} {k : ℕ}

abbrev Action (X : Type) := Triple X →ₗ[ℝ] Triple X

def readPort (p : Vec Port) (u : Triple X) : Vec X := ∑ j,p j • u j

def test [Fintype X] [Fintype J] (P : J → Vec Port) (G : End X) (u : Triple X) :=
  ∑ j,norm2 (G (readPort (P j) u))

def contract [Fintype X] [Fintype J] (P : J → Vec Port) (G : End X) (r : ℝ) (T : Action X) :=
  ∀ u,test P G (T u) ≤ r*test P G u

def block (e : Y × Z ≃ X) (T : Action Z) : Action X where
  toFun u j x := T (fun l z => u l (e ((e.symm x).1,z))) j (e.symm x).2
  map_add' u v := by
    funext j x
    exact congrFun (congrFun (map_add T
      (fun l z => u l (e ((e.symm x).1,z))) (fun l z => v l (e ((e.symm x).1,z)))) j) (e.symm x).2
  map_smul' c u := by
    funext j x
    exact congrFun (congrFun (map_smul T c
      (fun l z => u l (e ((e.symm x).1,z)))) j) (e.symm x).2

theorem block_eq (e : Y × Z ≃ X) (T : Action Z) (u : Triple X) (j : Port) (y : Y) (z : Z) :
    block e T u j (e (y,z)) = T (fun l w => u l (e (y,w))) j z := by simp [block]

def part (e : Y × Z ≃ X) (L : End Y) (u : Triple X) (y : Y) : Triple Z :=
  fun j z => L (fun b => u j (e (b,z))) y

theorem block_part [Fintype Y] (e : Y × Z ≃ X) (T : Action Z) (L : End Y) (u : Triple X) (y : Y) :
    part e L (block e T u) y = T (part e L u y) := by
  unfold part;simp only [block_eq]
  exact (commute_map L T (fun b j z => u j (e (b,z))) y).symm

def factored (e : Y × Z ≃ X) (G : End X) (L : End Y) (H : End Z) :=
  ∀ u y z,G u (e (y,z)) = H (fun c => L (fun b => u (e (b,c))) y) z

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
  {e : Y × Z ≃ X} {G : End X} {L : End Y} {H : End Z} {P : J → Vec Port} {r : ℝ}

theorem test_split (he : factored e G L H) (u : Triple X) :
    test P G u = ∑ y,test P H (part e L u y) := by
  have hh (p : Vec Port) (y : Y) :
      (fun c => L (fun b => readPort p u (e (b,c))) y) = readPort p (part e L u y) := by
    ext z
    have hu : (fun b => readPort p u (e (b,z))) = ∑ j,p j • (fun b => u j (e (b,z))) := by
      ext b;simp [readPort,Finset.sum_apply]
    rw [hu,map_sum]
    simp [readPort,part,Finset.sum_apply]
  unfold test
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold norm2 dot
  rw [←e.sum_comp,Fintype.sum_prod_type]
  simp only [he _ _ _,hh]

theorem contract.block {T : Action Z} (h : contract P H r T) (he : factored e G L H) :
    contract P G r (Bend.block e T) := by
  intro u
  rw [test_split he,test_split he,mul_sum]
  exact sum_le_sum fun y _ => by rw [block_part];exact h _

def backward (X : Type) (k : ℕ) : Word X k × X ≃ Word X (k+1) :=
  (Equiv.prodComm _ _).trans (consWords X k)

def site (T : Action X) : ∀ {k : ℕ},Fin k → Action (Word X k)
  | 0,i => Fin.elim0 i
  | k+1,i => Fin.cases (block (backward X k) T)
      (fun j => block (consWords X k) (site T j)) i

theorem contract.site {T : Action X} (h : contract P G r T) (i : Fin k) :
    contract P (tensor G k) r (Bend.site T i) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      have he : factored (backward X k) (tensor G (k+1)) (tensor G k) G := by
        intro u y z;exact tensor_head G u z y
      exact h.block he
    | succ i =>
      have he : factored (consWords X k) (tensor G (k+1)) G (tensor G k) := by
        intro u y z;exact tensor_tail G u y z
      exact (ih i).block he

end DirectProduct.Bend
