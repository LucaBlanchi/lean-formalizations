module

public import Proofs.BinaryEmbedding
public import Proofs.BinarySparseSpin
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


variable [NeZero n]

theorem dyadic (n : ℕ) [NeZero n] : 2*n ≤ 2^(Nat.log 2 n+2) ∧ 2^(Nat.log 2 n+2) ≤ 4*n := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hl := Nat.pow_log_le_self 2 (NeZero.ne n)
  rw [pow_succ] at hh
  rw [pow_add]
  constructor <;> linarith

omit [NeZero n] in
theorem section_cost {w : ℂ} (hw : IsPrimitiveRoot w (2^k)) (h : n ≤ 2^k) :
    Circuit (sectionDFT h w) ((8*k+8)*2^k) := by
  apply ((dft_cost hw).restrict _ _).mono
  simp only [Fintype.card_fin]
  linarith

theorem spin_cost (hr : r ≤ n) (c : Fin d → Word) :
    Circuit (spin (fun i => wave (cycle n) r (c i)) true)
      ((64*Nat.log 2 n+192+8*d)*n*2^d) := by
  let k := Nat.log 2 n+2
  obtain ⟨hl,hu⟩ := dyadic n
  have hh : n ≤ 2^k := by unfold k;omega
  let w := Complex.exp (2*Real.pi*Complex.I/(2^k:ℕ))
  have hw : IsPrimitiveRoot w (2^k) := Complex.isPrimitiveRoot_exp _ (by positivity)
  choose e he using fun i => embedded hw hl hh hr (c i)
  have he' : (fun i => wave (cycle n) r (c i)) =
      (fun i => sectionDFT hh w*diagonal (e i)*(sectionDFT hh w)ᴴ) := funext he
  rw [he',spin_factor]
  have hs := (section_cost hw hh).right (Cube d)
  apply ((hs.mul (sparse_spin e true)).mul hs.adj).mono
  simp only [Fintype.card_prod,Fintype.card_fin,cube_card]
  refine le_trans (le_of_eq (show _ = (16*k+16+2*d)*2^k*2^d by ring)) ?_
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_left _ hu).trans_eq (by unfold k;ring)


end Binary

end ManovaMoments
