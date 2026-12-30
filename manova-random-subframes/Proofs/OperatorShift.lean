module

public import Proofs.OperatorCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}

theorem spectral (h : A.IsHermitian) :
    ∃ (U : Matrix ι ι ℝ) (d : ι → ℝ), Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
      A = U * diagonal d * Uᴴ := by
  refine ⟨h.eigenvectorUnitary,h.eigenvalues,h.eigenvectorUnitary.2.1,h.eigenvectorUnitary.2.2,?_⟩
  simpa [Unitary.conjStarAlgAut_apply,Function.comp_def,Matrix.star_eq_conjTranspose] using
    h.spectral_theorem

theorem shift (h : A.IsHermitian) (hx : ∀ i, 0<x i) :
    ∀ᶠ r : ℝ in atTop, PosSemidef (A+r • diagonal x) := by
  obtain ⟨U,d,_,hr,rfl⟩ := spectral h
  obtain ⟨k,hk⟩ := (eventually_all.mpr fun i =>
    (eventually_ge_atTop (-(d i)))).exists
  have hh : PosSemidef (diagonal d+k • (1:Matrix ι ι ℝ)) := by
    rw [←diagonal_one,←diagonal_smul,diagonal_add,posSemidef_diagonal_iff]
    intro i
    simp only [Pi.smul_apply,smul_eq_mul,mul_one]
    linarith [hk i]
  have hw := hh.mul_mul_conjTranspose_same U
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,hr] at hw
  filter_upwards [eventually_all.mpr (fun i => eventually_ge_atTop (k/x i))] with r hr'
  have he : PosSemidef (r • diagonal x-k • (1:Matrix ι ι ℝ)) := by
    rw [←diagonal_one,←diagonal_smul,←diagonal_smul,diagonal_sub,posSemidef_diagonal_iff]
    intro i
    simp only [Pi.smul_apply,smul_eq_mul,mul_one]
    exact sub_nonneg.mpr ((div_le_iff₀ (hx i)).mp (hr' i))
  have hh' := hw.add he
  rwa [add_assoc,add_sub_cancel] at hh'

omit [Fintype ι] [DecidableEq ι] in
theorem sym_hermitian (A : Matrix ι ι ℝ) : (sym A).IsHermitian := by
  rw [IsHermitian,sym,conjTranspose_smul,star_trivial,conjTranspose_add,
    conjTranspose_conjTranspose,add_comm]

end Operator

end ManovaMoments
