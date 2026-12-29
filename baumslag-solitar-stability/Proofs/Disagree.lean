module
public import Proofs.Carry
public import Mathlib.Tactic.Abel
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical
namespace Clock
variable (D : Clock)

def B : Perm D.Space := D.T^D.n * D.A * (D.T^D.n)⁻¹

theorem increment (p : D.Space) :
    (D.B p).2 0 = p.2 0 + (D.spike (p.1+1) - D.spike p.1) := by
  obtain ⟨z,rfl⟩ := (D.T^D.n).surjective p
  have e : D.B ((D.T ^ D.n) z) = (D.T^D.n) (D.A z) := by
    rw [← Perm.mul_apply,B,mul_assoc,inv_mul_cancel,mul_one,Perm.mul_apply]
  rw [e,(D.cycle _).2,(D.cycle _).2,(D.cycle _).1]
  change z.2 0 + D.spike (z.1+1) = _
  abel

theorem moved (p : D.Space) : (D.B * D.A) p ≠ (D.A * D.B) p := by
  intro h
  have E := congrArg (fun z : D.Space => z.2 0) h
  have e : (D.B (D.A p)).2 0 = (D.B p).2 0 := E
  rw [increment,increment] at e
  exact D.different p.1 (add_left_cancel e)

theorem powers (k : ℤ) (p : D.Space) : (D.A^k) p = (p.1+k,p.2) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k:ℤ),zpow_add,zpow_one,Perm.mul_apply,ih]
    simp [A,add_assoc,add_comm]
  | pred k ih =>
    rw [sub_eq_add_neg,add_comm (-(k:ℤ)),zpow_add,zpow_neg,zpow_one,Perm.mul_apply,ih]
    simp [A,sub_eq_add_neg,add_assoc,add_comm]

theorem local_eq (p : D.Space) (e : D.digit (D.q*p.1+D.q) = D.digit (D.q*p.1)) :
    (D.T*D.A) p = (D.A^D.q*D.T) p := by
  rw [Perm.mul_apply,Perm.mul_apply,powers]
  have ee : D.spike (D.q*p.1+D.q) = D.spike (D.q*p.1) := by funext b; simp [spike,e]
  simp [T,A,mul_add,ee]
end Clock
end BSStability
