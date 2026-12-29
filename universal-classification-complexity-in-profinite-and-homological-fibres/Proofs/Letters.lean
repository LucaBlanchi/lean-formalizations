module

public import Proofs.GeneratorsGL

@[expose] public noncomputable section

namespace ProfiniteFibres.Line

open FreeGroup

abbrev Letter (n : ℕ) := Option (Fin n) × Bool

variable {n : ℕ}

def letter (l : Letter n) : W n := if l.2 then of l.1 else (of l.1)⁻¹

def perm (n : ℕ) : W n →* Equiv.Perm Point := proj.comp (rho n)

lemma cons_lemma (l : Letter n) (L : List (Letter n)) :
    mk (l::L) = letter l * mk L := by
  rcases l with ⟨i,u⟩
  cases u <;> rfl

def tr (n : ℕ) : W n := of none

lemma tr_apply (x : ℚ) : perm n (tr n) (some x) = some (x + M n) := by
  unfold perm; rw [MonoidHom.comp_apply]; unfold tr
  simp [proj,rho,gen,act,out,rep,shift_apply,M]

lemma tr_fix : perm n (tr n) none = none := by
  unfold perm; rw [MonoidHom.comp_apply]; unfold tr
  simp [proj,rho,gen,act,out,rep,shift_apply]

lemma tr_inv (x : ℚ) : perm n ((tr n)⁻¹) (some x) = some (x - M n) := by
  apply (perm n (tr n)).injective
  simp [tr_apply]

lemma tr_shift (k : ℤ) (x : ℚ) :
    perm n (tr n ^ k) (some x) = some (x + k * M n) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_comm (k:ℤ),zpow_add,zpow_one,_root_.map_mul,Equiv.Perm.mul_apply,ih,tr_apply]; simp; ring
  | pred k ih => rw [sub_eq_neg_add,zpow_add,zpow_neg,zpow_one,_root_.map_mul,Equiv.Perm.mul_apply,ih,tr_inv]; simp; ring

def side (s : Slot n) : W n := letter (some s.1,s.2)

def opp (s : Slot n) : Slot n := (s.1,!s.2)

lemma side_inf (s : Slot n) : perm n (side s) none = some (mark s) := by
  rcases s with ⟨i,u⟩
  change act (rho n _) _ = _
  cases u <;> simp [rho,side,letter,gen,act,out,rep,leg_apply,leg_inv,mark]

lemma side_apply (s : Slot n) (x : ℚ) (h : x ≠ mark (opp s)) :
    perm n (side s) (some x) = some (mark s - (x-mark (opp s))⁻¹) := by
  rcases s with ⟨i,u⟩
  change act (rho n _) _ = _
  cases u <;> simp [rho,side,letter,gen,act,out,rep,leg_apply,leg_inv,mark,opp,
    ← sub_eq_add_neg] at h ⊢ <;> try simp [sub_ne_zero.mpr h]
  all_goals have := sub_ne_zero.mpr h; field_simp ; ring_nf
  simp; intro he; apply h; linarith

end ProfiniteFibres.Line
