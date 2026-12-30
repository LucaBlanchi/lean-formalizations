module

public import Proofs.BinaryFlat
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


theorem scale (n : ℕ) (hn : 256 ≤ n) :
    ∃ k r : ℕ, 0 < r ∧ r ≤ 4^k ∧ 16*4^k*r ≤ n ∧
      (n:ℝ) + 1 - 16*4^k*r ≤ 16*Real.sqrt n := by
  let k := Nat.log 16 n
  let q := 4^k
  have he : 16^k = q^2 := by rw [show (16:ℕ)=4^2 by rfl,←pow_mul,pow_mul']
  have hlo : q^2 ≤ n := he ▸ Nat.pow_log_le_self _ (by omega)
  have hhi : n < q * (16*q) := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 16) n
    change n < 16^(k+1) at hh
    rw [pow_succ,he] at hh
    linarith
  have hk : 2 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hq : 16 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 4) hk
  let r := n/(16*q)
  have h0 : 0 < r := Nat.div_pos (by nlinarith) (by omega)
  have h1 : r ≤ q := (Nat.div_lt_of_lt_mul (by rwa [mul_comm] : n < 16*q*q)).le
  have h2 : 16*q*r ≤ n := Nat.mul_div_le _ _
  refine ⟨k,r,h0,h1,h2,?_⟩
  have h3 : n < 16*q*(r+1) := Nat.lt_mul_div_succ _ (by omega : 0 < 16*q)
  have h4 : (q:ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hlo)
  have h5 : (n:ℝ)+1 ≤ 16*↑q*(↑r+1) := by exact_mod_cast Nat.succ_le_of_lt h3
  have h6 : (q:ℝ)=4^k := by simp [q]
  rw [←h6]
  linarith

theorem orders (n : ℕ) (hn : 256 ≤ n) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I), Fintype.card I ≤ n ∧
      (n:ℝ) + 1 - Fintype.card I ≤ 16*Real.sqrt n ∧ ∃ A : Mat I, Flat A := by
  obtain ⟨k,r,hr,h1,h2,h3⟩ := scale n hn
  let : NeZero r := ⟨hr.ne'⟩
  obtain ⟨I,hI,dI,he,A,hA⟩ := supply h1
  refine ⟨I,hI,dI,he.trans_le h2,?_,A,hA⟩
  rw [he];push_cast;exact h3

theorem Flat.reindex (A : Mat ι) (h : Flat A) (e : κ ≃ ι) : Flat (A.submatrix e e) := by
  refine ⟨fun i j => h.sign _ _,?_,?_⟩
  swap
  · rw [Fintype.card_congr e];exact h.fast.relabel e e
  rw [conjTranspose_submatrix,submatrix_mul_equiv,h.energy,Fintype.card_congr e]
  change (Fintype.card ι:ℂ) • (1:Mat ι).submatrix e e = _
  rw [submatrix_one_equiv]


end Binary

end ManovaMoments
