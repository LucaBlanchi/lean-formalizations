module
public import Proofs.Shift.Quot

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

def line (x : P) (c : Record) := x ∈ D₁ ∧ ∀ v, current x v = c v - c (v-step)

variable {x y : P} {c d : Record}
lemma line.unique (h : line x c) (k : line x d) : c = d := by
  apply sub_eq_zero.mp
  apply rigid
  intro v
  have H := (h.2 v).symm.trans (k.2 v)
  have T := (h.2 (v+step)).symm.trans (k.2 (v+step))
  rw [add_sub_cancel_right] at T
  simp only [lap,Finsupp.sub_apply]
  omega

lemma line.mul (h : line x c) (k : line y d) : line (x*y) (c+d) := by
  refine ⟨D₁.mul_mem h.1 k.1,fun v => ?_⟩
  rw [current_mul h.1 k.1, Pi.add_apply,h.2,k.2,Finsupp.add_apply,Finsupp.add_apply]
  ring

lemma line.inv (h : line x c) : line x⁻¹ (-c) := by
  refine ⟨D₁.inv_mem h.1,fun v => ?_⟩
  rw [current_inv h.1,Pi.neg_apply,h.2,Finsupp.neg_apply,Finsupp.neg_apply]
  ring

lemma empty_line (h : x ∈ D₂) : line x 0 :=
  ⟨derivedSeries_antitone P (by decide : 1 ≤ 2) h,by simp [quiet h]⟩

lemma one_line : line 1 0 := empty_line D₂.one_mem
lemma line.zero (h : line x 0) : x ∈ D₂ :=
  one_of_quiet h.1 (funext fun v => by simp [h.2])

lemma line.exists_for (h : x ∈ D₁) : ∃ c, line x c :=
  ⟨(ledger h).choose,h,fun v => by rw [current,dite_eq_left h]⟩

lemma line.test (z : P) : line (cj z a) (atom (index z)) := by
  refine ⟨hatom _,fun v => ?_⟩
  obtain ⟨_,h,k⟩ := ((stabilizes (hatom z) v).and (atomic z v)).exists
  exact h.symm.trans k

def shift (v : Plane) : Record ≃+ Record :=
  Finsupp.domCongr (Equiv.addLeft v)

lemma at_shift (v i : Plane) : shift v c i = c (i - v) := by
  rw [shift,Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
  simp [sub_eq_neg_add]

lemma shift_atom (v i : Plane) : shift v (atom i) = atom (v+i) := by
  rw [shift,atom,Finsupp.domCongr_apply,Finsupp.equivMapDomain_single]
  rfl

lemma line.conj (h : line x c) (z : P) : line (cj z x) (shift (index z) c) := by
  refine ⟨(derivedSeries_normal P 1).conj_mem _ h.1 z,fun v => ?_⟩
  rw [current_cj h.1,h.2,at_shift,at_shift,sub_right_comm]

lemma line.pow (h : line x c) (k : ℤ) : line (x^k) (k • c) := by
  induction k using Int.inductionOn' _ 0 with
  | zero => simpa using one_line
  | succ k _ ih => rw [zpow_add,zpow_one,add_smul,one_smul];exact ih.mul h
  | pred k _ ih => rw [zpow_sub,zpow_one,sub_smul,one_smul,sub_eq_add_neg]; exact ih.mul h.inv

lemma atomZ (v : Plane) (k : ℤ) : k • atom v = Finsupp.single v k := by
  simp [atom]

lemma record_surj (c : Record) : ∃ x, line x c := by
  induction c using Finsupp.induction with
  | zero => exact ⟨_,one_line⟩
  | single_add v k t _ _ ih =>
    obtain ⟨w,hw⟩ := ih
    have H := (line.test (pick v)).pow k
    rw [picked,atomZ] at H
    exact ⟨_,H.mul hw⟩

end FiniteResidual.Shift
