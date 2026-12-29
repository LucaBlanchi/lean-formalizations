module
public import Proofs.Out

@[expose] public section
noncomputable section
namespace Cheeger.Code
open Stacks Classical Finset
variable (D : Code)

def unitMove (j : ℕ) := (D.time^j)⁻¹ * D.light * D.time^j

theorem unit_formula (j : ℕ) (s : State) :
    (D.unitMove j).val s =
      ⟨s.z,s.count + Pi.single (s.z+j) 1,D.act (s.z+j) s.stack⟩ := by
  apply (D.time^j).val.injective
  change ((D.time^j * D.unitMove j).val s) = _
  rw [unitMove,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  change D.lamp ((D.time^j).val s) = _
  rw [time_pow,time_pow]
  rfl

theorem cross {i j : ℤ} (h : D.allow (j-i)) : Commute (D.act i) (D.act j) := by
  have hc (b c : Bool) : Commute (toggle D.edge (i,b)) (toggle D.edge (j,c)) :=
    commute _ D.swap _ _ h
  exact ((hc true true).mul_right (hc true false)).mul_left
    ((hc false true).mul_right (hc false false))

theorem exchange (i j : ℕ) (h : D.allow ((j:ℤ)-i)) :
    Commute (D.unitMove i) (D.unitMove j) := by
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro s
  change (D.unitMove i).val ((D.unitMove j).val s) = (D.unitMove j).val ((D.unitMove i).val s)
  rw [unit_formula,unit_formula,unit_formula,unit_formula]
  have hc := D.cross (i := s.z+i) (j := s.z+j) (by simpa)
  simp only [add_right_comm s.count (Pi.single (s.z+j) 1) (Pi.single (s.z+i) 1)]
  exact congrArg (fun w : Equiv.Perm (Store Label) => State.mk _ _ (w s.stack)) hc.eq

theorem power_formula (j k : ℕ) (s : State) :
    ((D.unitMove j ^ k).val s).z = s.z ∧
    ∀ z, ((D.unitMove j ^ k).val s).count z = s.count z + if z = s.z+j then (k:ℤ) else 0 := by
  induction k with
  | zero =>
    change s.z = s.z ∧ ∀ z, s.count z = _
    simp
  | succ k ih =>
    rw [pow_succ']
    refine ⟨?_,?_⟩
    · change ((D.unitMove j).val ((D.unitMove j ^ k).val s)).z = _
      rw [unit_formula,ih.1]
    intro z
    change ((D.unitMove j).val ((D.unitMove j ^ k).val s)).count z = _
    simp only [unit_formula,ih.1,Pi.add_apply,ih.2,Pi.single_apply]
    split <;> simp [add_assoc]

end Cheeger.Code
