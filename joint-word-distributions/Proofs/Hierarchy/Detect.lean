module
public import Proofs.Hierarchy.Binary
public import Proofs.Test
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical WordTests
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra
variable {a b : K} {s r n : ℕ}

open Matrix
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) F
abbrev Bits (n : ℕ) := Fin (n+1) → F
abbrev Wide (n : ℕ) := Matrix (Fin n) (Fin (n+1)) F

def commPart (C : Mat n) (t : Bits n) : Wide n :=
  Matrix.of fun i => Fin.cons (t i.succ)
    (fun j => (if i = j then t 0 else 0) + C i j * t j.succ)
def squarePart (C : Mat n) : Wide n :=
  Matrix.of fun i => Fin.cons 0 (C i)
def testMatrix (C : Mat n) (t : Bits n) (a : K) := pencil (commPart C t) (squarePart C) a

def relators (C : Mat n) : Words (n+1) n := fun i =>
  let u := FreeGroup.of (0 : Fin (n+1))
  let v := FreeGroup.of i.succ
  (u*v)*(v*u)⁻¹ * (List.ofFn (fun j => if C i j = 0 then 1
    else (FreeGroup.of j.succ : FreeGroup (Fin (n+1)))^2)).prod

theorem central_add (x y : K) : centre a x * centre a y = centre a (x+y) := by
  ext <;> simp [centre]

omit [Fintype K] [CharP K 2] in
theorem central_eq (x : K) : centre a x = 1 ↔ x = 0 := by
  exact ⟨fun h => congrArg Box.z h, by rintro rfl;rfl⟩

theorem comm_eval (p q : Box a) :
    p*q*(q*p)⁻¹ = centre a (p.s • (a*q.x)+q.s • (a*p.x)) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext <;> simp [centre,pair_com q.x p.x,add_comm]
  grind [CharTwo.add_self_eq_zero]

theorem centre_ofFn (x : Fin n → K) :
    (List.ofFn (fun i => centre a (x i))).prod = centre a (∑ i, x i) := by
  induction n with
  | zero => simp [centre];rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,Fin.sum_univ_succ,← central_add]
    exact congrArg (_ * ·) (ih (x ∘ Fin.succ))

def bitSum (C : Mat n) (t : Bits n) (x : Fin (n+1) → K) (a : K) (i : Fin n) :=
  t 0 • (a*x i.succ) + t i.succ • (a*x 0) +
    ∑ j, C i j • (x j.succ + t j.succ • (a*x j.succ))

theorem eval_relator (C : Mat n) (X : Fin (n+1) → Box a) (i : Fin n) :
    FreeGroup.lift X (relators C i) =
    centre a (bitSum C (fun j => (X j).s) (fun j => (X j).x) a i) := by
  unfold relators bitSum
  dsimp only
  simp only [map_mul,map_inv,FreeGroup.lift_apply_of,comm_eval,map_list_prod,List.map_ofFn]
  conv_rhs => rw [← central_add,← centre_ofFn]
  congr 2
  apply congrArg List.ofFn
  funext j
  rcases bit (C i j) with h|h
  · simp [h];rfl
  · simp [h,sq,square]

end TwoProfiles
