module

public import Proofs.Numerals
public import Proofs.HarmonicChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {n : ℕ} [NeZero n] {w : ℂ}

attribute [local instance] twoAtLeastTwo in
/-- On each pair k < −k take the cosine at k and the sine at −k.
Self-inverse frequencies give the real characters. -/
def waves (n : ℕ) [NeZero n] (w : ℂ) : Mat (Fin n) :=
  of fun k j => ((if k < -k then Real.sqrt 2 * (dft n w k j).re
    else if -k < k then Real.sqrt 2 * (dft n w (-k) j).im
    else (dft n w k j).re : ℝ) : ℂ)

theorem dft_neg (hw : IsPrimitiveRoot w n) (k j : Fin n) :
    dft n w (-k) j = conj (dft n w k j) := by
  simp only [dft,of_apply,map_div₀,map_pow,Complex.conj_ofReal,Fin.val_neg,
    ←Complex.inv_eq_conj (hw.norm'_eq_one (NeZero.ne _)),inv_pow]
  by_cases hk : k=0
  · simp [hk]
  rw [ite_eq_right hk]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_add,←add_mul,Nat.sub_add_cancel (Nat.le_of_lt k.isLt),pow_mul,hw.pow_eq_one,one_pow]

def rowTerm (U : Mat (Fin n)) (k i j : Fin n) := conj (U k i) * U k j

theorem waves_pair (hw : IsPrimitiveRoot w n) {k : Fin n} (hk : k < -k) (i j : Fin n) :
    rowTerm (waves n w) k i j + rowTerm (waves n w) (-k) i j =
      rowTerm (dft n w) k i j + rowTerm (dft n w) (-k) i j := by
  simp only [rowTerm,waves,of_apply,neg_neg,ite_eq_left hk,ite_eq_right (not_lt.mpr hk.le),
    Complex.conj_ofReal,dft_neg hw,starRingEnd_self_apply]
  have h : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring_nf
  all_goals rw [h];ring

theorem waves_any (hw : IsPrimitiveRoot w n) (k i j : Fin n) :
    rowTerm (waves n w) k i j + rowTerm (waves n w) (-k) i j =
      rowTerm (dft n w) k i j + rowTerm (dft n w) (-k) i j := by
  rcases lt_trichotomy k (-k) with hl | he | hg
  · exact waves_pair hw hl i j
  · have hh (l : Fin n) : waves n w k l = dft n w k l := by
      have h := dft_neg hw k l
      rw [←he] at h
      have hi := congrArg Complex.im h
      simp only [Complex.conj_im] at hi
      simp only [waves,of_apply,←he,lt_self_iff_false,ite_false]
      apply Complex.ext
      · rfl
      rw [Complex.ofReal_im];linarith
    rw [←he]
    simp only [rowTerm,hh]
  rw [add_comm,add_comm (rowTerm (dft n w) k i j)]
  simpa only [neg_neg] using waves_pair hw (k:=-k) (by rwa [neg_neg]) i j

theorem waves_sum (hw : IsPrimitiveRoot w n) (S : Finset (Fin n))
    (hs : ∀ k ∈ S, -k ∈ S) (i j : Fin n) :
    ∑ k ∈ S, rowTerm (waves n w) k i j = ∑ k ∈ S, rowTerm (dft n w) k i j := by
  have hh (A : Mat (Fin n)) : (∑ k ∈ S, rowTerm A (-k) i j) = ∑ k ∈ S, rowTerm A k i j :=
    sum_nbij' Neg.neg Neg.neg hs hs (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun _ _ => rfl)
  have he := sum_congr (s₁:=S) rfl (fun k _ => waves_any hw k i j)
  rw [sum_add_distrib,sum_add_distrib,hh,hh] at he
  linear_combination (norm := ring) he/2

theorem waves_unit (hw : IsPrimitiveRoot w n) : waves n w * (waves n w)ᴴ = 1 := by
  apply mul_eq_one_comm.mpr
  rw [←mul_eq_one_comm.mp (dft_unit (NeZero.pos n) hw)]
  ext i j
  exact waves_sum hw univ (fun _ _ => mem_univ _) i j

end ManovaMoments
