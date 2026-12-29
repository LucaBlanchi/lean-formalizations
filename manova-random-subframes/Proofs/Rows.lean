module

public import Proofs.CapBound
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open scoped ComplexOrder ComplexConjugate
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def rotateDiag (U : Mat κ) (c : κ → ℝ) := U * diagonal (fun i => (c i:ℂ)) * Uᴴ
def weights (U T : Mat κ) (i : κ) := ((Uᴴ * T * U) i i).re

omit [DecidableEq κ] in
theorem weights_pos (U : Mat κ) {T : Mat κ} (ht : T.PosSemidef) (i : κ) : 0 ≤ weights U T i :=
  (Complex.nonneg_iff.mp (ht.conjTranspose_mul_mul_same U).diag_nonneg).1

theorem weights_sum (U T : Mat κ) (hu : U * Uᴴ = 1) :
    ∑ i, weights U T i = rt T := by
  have he : rt (Uᴴ * T * U) = rt T := by rw [rt,trace_mul_cycle,hu,one_mul];rfl
  simpa only [rt,trace,diag_apply,Complex.re_sum,weights] using he

theorem rotate_star (U : Mat κ) (c : κ → ℝ) : (rotateDiag U c).IsHermitian := by
  have hd : (diagonal (fun i => (c i:ℂ)))ᴴ = diagonal (fun i => (c i:ℂ)) := by
    ext i j
    by_cases h : i=j
    · simp [h]
    simp [diagonal_apply_ne _ h,diagonal_apply_ne _ (Ne.symm h)]
  rw [IsHermitian,rotateDiag,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    hd,Matrix.mul_assoc]

theorem rotate_trace (U T : Mat κ) (c : κ → ℝ) :
    rt (rotateDiag U c * T) = ∑ i, c i * weights U T i := by
  rw [rt,rotateDiag,Matrix.mul_assoc _ Uᴴ,trace_mul_comm,←Matrix.mul_assoc]
  simp [weights,trace,Complex.re_sum,mul_diagonal,Complex.mul_re,mul_comm]

theorem rotate_zero (U : Mat κ) (c : κ → ℝ) (hu : U * Uᴴ = 1) :
    rt (rotateDiag U c) = ∑ i, c i := by
  have h' : Uᴴ * U = 1 := mul_eq_one_comm.mp hu
  rw [rt,rotateDiag,trace_mul_cycle,h',one_mul,trace_diagonal,Complex.re_sum]
  simp

theorem rotate_cross (U : Mat κ) (c : κ → ℝ) (hu : U * Uᴴ = 1) (p : ℝ)
    (B : Matrix κ ι ℂ) :
    p * cross p B (rotateDiag U c * B) = ∑ i, c i * (1-weights U (T p B) i) := by
  rw [cross_trace _ _ (rotate_star _ _),rotate_zero _ _ hu,rotate_trace,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem rotate_mul (U : Mat κ) (hu : U * Uᴴ = 1) (c d : κ → ℝ) :
    rotateDiag U c * rotateDiag U d = rotateDiag U (fun i => c i * d i) := by
  have h' : Uᴴ * U = 1 := mul_eq_one_comm.mp hu
  rw [rotateDiag,rotateDiag,rotateDiag,←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ,
    h',mul_one,Matrix.mul_assoc U (diagonal _),diagonal_mul_diagonal]
  simp

omit [DecidableEq ι] in
theorem rotate_energy (U : Mat κ) (hu : U * Uᴴ = 1) (c d : κ → ℝ) (T : Mat κ)
    (B : Matrix κ ι ℂ) (hb : B*Bᴴ = rotateDiag U d) :
    rt ((rotateDiag U c * B)ᴴ * T * (rotateDiag U c * B)) =
     ∑ i, c i^2 * d i * weights U T i := by
  let L := rotateDiag U c * B
  have he : L * Lᴴ = rotateDiag U (fun i => c i^2 * d i) := by
    unfold L
    rw [conjTranspose_mul,(rotate_star _ _).eq,←Matrix.mul_assoc,Matrix.mul_assoc _ B Bᴴ,
      hb,rotate_mul _ hu,rotate_mul _ hu]
    congr 1;funext i;ring
  change rt (Lᴴ*T*L) = _
  rw [rt,trace_mul_cycle,he]
  exact rotate_trace _ _ _

end ManovaMoments
