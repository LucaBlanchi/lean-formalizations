module

public import Proofs.BinaryGolay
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

def splice (m : ℕ) (a b : Word) (j : ℕ) := if j<m then a j else b (j-m)

theorem wave_splice (T : Mat ι) (m n : ℕ) (a b : Word) :
    wave T (m+n) (splice m a b) = wave T m a + wave T n b * T^m := by
  rw [wave,wave,wave,sum_range_add,Matrix.sum_mul]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [splice,ite_eq_left (mem_range.mp hi)]
  refine sum_congr rfl fun i hi => ?_
  rw [splice,ite_eq_right (by omega),Nat.add_sub_cancel_left,add_comm m i,pow_add,Matrix.smul_mul]

theorem wave_zero (T : Mat ι) (m : ℕ) : wave T m 0 = 0 := by simp [wave]

theorem wave_add (T : Mat ι) (m : ℕ) (a b : Word) :
    wave T m (a+b) = wave T m a + wave T m b := by
  simp [wave,add_smul,sum_add_distrib]

theorem wave_sub (T : Mat ι) (m : ℕ) (a b : Word) :
    wave T m (a-b) = wave T m a - wave T m b := by
  simp [wave,sub_smul,sum_sub_distrib]

theorem shift (T : Mat ι) (ht : T*Tᴴ=1) (m : ℕ) (A : Mat ι) :
    A*T^m*(A*T^m)ᴴ = A*Aᴴ := by
  rw [conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc _ (T^m),cancel_powers T ht,
    Matrix.mul_one]

theorem Golay.double (h : Golay n) : Golay (2*n) := by
  obtain ⟨a,b,hd,he⟩ := h
  rw [two_mul]
  refine ⟨splice n (a+b) 0,splice n 0 (a-b),?_,?_⟩
  · intro j hj
    by_cases h : j<n
    · rcases hd j h with ⟨ha|ha,hb⟩|⟨ha,hb|hb⟩ <;>
        norm_num [splice,h,DisjointSigns,Sign,ha,hb]
    rcases hd (j-n) (by omega) with ⟨ha|ha,hb⟩|⟨ha,hb|hb⟩ <;>
      norm_num [splice,h,DisjointSigns,Sign,ha,hb]
  intro I _ _ T ht
  rw [wave_splice,wave_splice,wave_zero,Matrix.zero_mul,add_zero,zero_add,shift T ht,
    wave_add,wave_sub,Nat.cast_add,add_smul,←he I T ht]
  simp only [conjTranspose_add,conjTranspose_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub]
  abel

theorem Golay.pow (h : Golay n) (k : ℕ) : Golay (n*2^k) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ,←mul_assoc,mul_comm _ 2];exact ih.double

end Binary

end ManovaMoments
