module

public import Proofs.NoisePrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

variable {M N x : ℝ}

def rval (M N x : ℝ) := (N-x)*(M-x-1)/((M-x)*(N-x-1))

theorem rval_pos (h : x+1<M) (hn : M≤N) : 0 < rval M N x :=
  div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

theorem rval_log (hm : 0<M) (h : x+1<M) (hn : M≤N) :
    log (rval M N x) = b M N x - b M N (x+1) := by
  have h1 : 0<N := hm.trans_le hn
  have h2 : 0<M-x := by linarith
  have h3 : 0<N-x := by linarith
  have h4 : 0<M-x-1 := by linarith
  have h5 : 0<N-x-1 := by linarith
  rw [b,b,←sub_sub,←sub_sub,←log_div (by positivity) (by positivity),rval]
  congr 1;field_simp

theorem rval_mul (h : x+1<M) (hn : M≤N) :
    (N-x)*(N-x-1)*rval M N x = (N-x)^2 - (N-x)^2/(M-x) := by
  have h1 : 0<M-x := by linarith
  have h2 : 0<N-x-1 := by linarith
  rw [rval];field_simp

theorem b_zero (hm : 0<M) (hn : M ≤ N) : b M N 0=0 := by
  rw [b_eq hm hn hm,sub_zero,sub_zero,div_self hm.ne',div_self (hm.trans_le hn).ne',sub_self]


end Noise

end ManovaMoments
