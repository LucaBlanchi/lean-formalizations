module

public import Proofs.BiasPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

namespace Phases
variable {Q : Mat ι} (h : Phases Q)

def roots := h.square_hermitian.eigenvalues

theorem traces (r : ℕ) :
    trace ((square Q)^r) = ∑ i, (h.roots i:ℂ)^r := by
  let U := (h.square_hermitian.eigenvectorUnitary : Mat ι)
  have hu : U*Uᴴ=1 := h.square_hermitian.eigenvectorUnitary.2.2
  have he (k : ℕ) : square Q ^ k = rotateDiag U (fun i => h.roots i ^ k) := by
    induction k with
    | zero => simp [scalar_rotate U hu]
    | succ k ih =>
      rw [pow_succ,ih,show square Q = rotateDiag U h.roots from h.square_hermitian.spectral_theorem,
        rotate_mul _ hu]
      simp only [pow_succ]
  rw [he,rotateDiag,trace_mul_cycle,mul_eq_one_comm.mp hu,Matrix.one_mul,trace_diagonal]
  simp

theorem roots_zero : ∑ i, h.roots i = 0 := by
  have hh := h.traces 1
  simp [trace,square,h.diag,←Complex.ofReal_sum] at hh
  exact_mod_cast hh.symm

theorem roots_sq [Nonempty ι] : ∑ i, h.roots i ^ 2 ≤ 1 := by
  have hh := h.square_fro
  rw [fro_to_rt,h.square_hermitian.eq,←sq,rt,h.traces] at hh
  simpa only [←Complex.ofReal_pow,←Complex.ofReal_sum,Complex.ofReal_re] using hh

theorem root_abs [Nonempty ι] (i : ι) : |h.roots i| ≤ 1 := by
  have ht := (single_le_sum (f:=fun i => h.roots i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans h.roots_sq
  nlinarith [sq_abs (h.roots i)]

theorem det (x : ℝ) :
    ((1-(x:ℂ) • square Q).det).re = ∏ i, (1-x*h.roots i) := by
  let U := h.square_hermitian.eigenvectorUnitary
  have hu : star (U:Mat ι) * U = 1 := U.2.1
  let e := h.roots
  have he : 1-(x:ℂ) • square Q = Unitary.conjStarAlgAut ℂ (Mat ι) U
      (diagonal (fun i => ((1-x*e i:ℝ):ℂ))) := by
    have hh : diagonal (fun i => ((1-x*e i:ℝ):ℂ)) =
        1-(x:ℂ) • diagonal (RCLike.ofReal ∘ e : ι → ℂ) := by
      rw [←diagonal_smul,←diagonal_one,diagonal_sub]
      congr 1;funext i;simp
    rw [hh,map_sub,map_one,map_smul]
    exact congrArg (fun M => 1-(x:ℂ) • M) h.square_hermitian.spectral_theorem
  rw [he,Unitary.conjStarAlgAut_apply,det_mul,det_mul,mul_comm _ (Matrix.det (star _)),←mul_assoc,
    ←det_mul,hu,det_one,one_mul,det_diagonal,←Complex.ofReal_prod,Complex.ofReal_re]

theorem root_pos [Nonempty ι] {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (i : ι) :
    0 < 1-x*h.roots i := sub_pos.mpr
      ((mul_le_of_le_one_right hx ((le_abs_self _).trans (h.root_abs i))).trans_lt hx')

theorem log_det [Nonempty ι] {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    Real.log ((1-(x:ℂ) • square Q).det).re = ∑ i, Real.log (1-x*h.roots i) := by
  rw [h.det,Real.log_prod (fun i _ => (h.root_pos hx hx' i).ne')]
end Phases

end Bias

end ManovaMoments
