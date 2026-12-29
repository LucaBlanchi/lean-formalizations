module

public import Proofs.Growth
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public noncomputable section

namespace PadicBetti

open Classical MvPolynomial

variable {p : ℕ} {A : ℕ → ℕ} {ι : Type}

theorem trunc_dvd (p : ℕ) (A : ℕ → ℕ) (c : ℤ) (F : ℕ → Prop) (n : ℕ) :
    (p : ℤ)^A n ∣ trunc p A c F (n+1) - trunc p A c F n := by
  rw [trunc, add_sub_cancel_left]
  split
  · exact dvd_mul_left _ _
  · exact dvd_zero _

theorem trunc_compat (p : ℕ) (hA : StrictMono A) (c : ℤ) (F : ℕ → Prop) (n : ℕ) :
    (p : ℤ)^n ∣ trunc p A c F (n+1) - trunc p A c F n :=
  dvd_trans (pow_dvd_pow _ (hA.id_le n)) (trunc_dvd p A c F n)

theorem trunc_residue (p : ℕ) (hA : StrictMono A) (c : ℤ) (F : ℕ → Prop) {n m k : ℕ}
    (hnm : n ≤ m) (hk : k ≤ A n) :
    (trunc p A c F m : ZMod (p^k)) = (trunc p A c F n : ZMod (p^k)) := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih,eq_comm,ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]
    exact dvd_trans (pow_dvd_pow _ (hk.trans (hA.monotone hm))) (trunc_dvd ..)

variable [Fact p.Prime]

def digits (p : ℕ) [Fact p.Prime] (hA : StrictMono A) (c : ℤ) (F : ℕ → Prop) : ℤ_[p] :=
  PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p (trunc_compat p hA c F))

theorem digits_residue (hA : StrictMono A) (c : ℤ) (F : ℕ → Prop) (n : ℕ) :
    PadicInt.toZModPow n (digits p hA c F) = (trunc p A c F n : ZMod (p^n)) :=
  PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p (trunc_compat p hA c F) n

theorem digits_residue_at (hA : StrictMono A) (c : ℤ) (F : ℕ → Prop) (n : ℕ) :
    PadicInt.toZModPow (A n) (digits p hA c F) = (trunc p A c F n : ZMod (p^A n)) := by
  rw [digits_residue]
  exact trunc_residue p hA c F (hA.id_le n) le_rfl

theorem eval_residue (hA : StrictMono A) (c : ℤ) (F : ι → ℕ → Prop)
    (n : ℕ) (P : MvPolynomial ι ℤ) :
    PadicInt.toZModPow (A n) (aeval (fun i => digits p hA c (F i)) P) =
      (eval (fun i => trunc p A c (F i) n) P : ZMod (p^A n)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hp hq => simp [hp,hq]
  | mul_X P j hp => simp [hp,digits_residue_at]

end PadicBetti
