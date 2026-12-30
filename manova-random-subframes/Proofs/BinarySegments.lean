module

public import Proofs.BinaryPack
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Binary
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n d r k : ℕ}


theorem nil : Golay 0 := check 0 0 0 (by decide +kernel)

theorem step (h : 16 ≤ r) : ∃ l, Golay l ∧ l ≤ r ∧ 4*(r-l) ≤ r := by
  let d := Nat.log 2 (r/16)
  have hlo : 2^d ≤ r/16 := Nat.pow_log_le_self _ (by omega)
  have hhi : r/16 < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hhi
  by_cases h : r<20*2^d
  · exact ⟨16*2^d,by simpa [pow_add,mul_comm] using single.pow (d+4),by omega,by omega⟩
  by_cases h' : r<26*2^d
  · exact ⟨20*2^d,by convert ten.pow (d+1) using 1; rw [pow_succ]; ring,by omega,by omega⟩
  exact ⟨26*2^d,twenty_six.pow d,by omega,by omega⟩

theorem small (h : r ≤ 15) : Packed r 7 := by
  have two : Golay 2 := single.double
  have four : Golay 4 := two.double
  have eight : Golay 8 := four.double
  have triple {a b c : ℕ} (ha : Golay a) (hb : Golay b) (hc : Golay c) :
      Packed (a+(b+(c+0))) 7 := (((packed_zero 1).add hc).add hb).add ha
  interval_cases r
  · exact triple nil nil nil
  · exact triple single nil nil
  · exact triple two nil nil
  · exact triple two single nil
  · exact triple four nil nil
  · exact triple four single nil
  · exact triple four two nil
  · exact triple four two single
  · exact triple eight nil nil
  · exact triple eight single nil
  · exact triple ten nil nil
  · exact triple ten single nil
  · exact triple ten two nil
  · exact triple ten two single
  · exact triple ten four nil
  · exact triple ten four single

theorem segments (h : r ≤ 4^k) : Packed r (2*(k+1)+1) := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero] at h
    interval_cases r
    · exact packed_zero _
    · exact (packed_zero 1).add single
  | succ k ih =>
    rw [pow_succ] at h
    by_cases hr : 16 ≤ r
    · obtain ⟨l,hl,e,t⟩ := step hr
      have hh := (ih (r:=r-l) (by omega)).add hl
      rw [Nat.add_sub_of_le e] at hh
      convert hh using 1
    cases k with
    | zero =>
      norm_num at h
      interval_cases r
      · exact packed_zero _
      · exact ((packed_zero 1).add single).add nil
      · exact ((packed_zero 1).add single.double).add nil
      · exact ((packed_zero 1).add single.double).add single
      · exact ((packed_zero 1).add single.double.double).add nil
    | succ k =>
      clear ih h
      induction k with
      | zero => exact small (by omega)
      | succ k ih =>
        convert ih.add nil using 1; omega


end Binary

end ManovaMoments
