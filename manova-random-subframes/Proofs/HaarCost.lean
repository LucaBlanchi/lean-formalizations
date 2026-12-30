module

public import Proofs.HaarEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

variable {m n k : ℕ} {ε : ℝ} {e : OrthonormalBasis (Fin n) ℝ E} {T : Rot E}

theorem raw_cost (h : Good (coords e) B γ ε a b c k T)
    (hr : |r-γ| ≤ ε) (hn : finrank ℝ B ≤ n) :
    let P := (raw e B T)ᴴ * raw e B T
    diagCost P r + offFourth P ≤ 8*ε^2*n := by
  let Z := raw e B T
  let P := Zᴴ*Z
  change diagCost P r + offFourth P ≤ _
  have hz : Z*Zᴴ=1 := raw_ortho e B T
  have hf : fro P = (finrank ℝ B:ℝ) := by
    rw [fro_to_rt]
    unfold P
    rw [conjTranspose_mul,conjTranspose_conjTranspose,←Matrix.mul_assoc,Matrix.mul_assoc Zᴴ Z,
      hz,Matrix.mul_one,rt,trace_mul_comm,hz,←rt,rt_one,Fintype.card_fin]
  have hd : diagCost P r ≤ n*(2*ε)^2 := by
    have hh (i : Fin n) : ‖P i i-r‖^2 ≤ (2*ε)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      unfold P Z
      rw [raw_entry,real_inner_self_eq_norm_sq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      have he := diagonal_bounds h i
      unfold energy at he
      rw [abs_le]
      obtain ⟨hl,hu⟩ := abs_le.mp hr
      constructor <;> linarith
    simpa [diagCost] using sum_le_sum (s:=univ) (fun i _ => hh i)
  have ho : offFourth P ≤ (2*ε)^2*fro P := by
    rw [offFourth,fro,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    split
    · positivity
    next hij =>
      rw [show (4:ℕ)=2+2 from rfl,pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (entry_bounds h hij) _) (sq_nonneg _)
  rw [hf] at ho
  have hh : (finrank ℝ B:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hd,ho,mul_le_mul_of_nonneg_left hh (sq_nonneg (2*ε))]


end Haar

end ManovaMoments
