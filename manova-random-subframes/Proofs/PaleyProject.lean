module

public import Proofs.PaleyPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ} {Q : Mat ι}

variable {P : Mat ι}

/-- An orthogonal projection is the row Gram matrix of an isometry. -/
theorem projection_rows (h : Projection P) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (B : Matrix κ ι ℂ),
      B*Bᴴ=1 ∧ Bᴴ*B=P := by
  classical
  have hh : IsHermitian P := h.star
  let U := (hh.eigenvectorUnitary : Mat ι)
  let d (i : ι) := (hh.eigenvalues i:ℂ)
  have he : P=U * diagonal d * Uᴴ := hh.spectral_theorem
  have hu : Uᴴ*U=1 := hh.eigenvectorUnitary.2.1
  have hc : diagonal d=Uᴴ*P*U := by rw [he,←Matrix.mul_assoc,←Matrix.mul_assoc,hu,Matrix.one_mul,
    Matrix.mul_assoc,hu,Matrix.mul_one]
  have hid : diagonal d * diagonal d=diagonal d := by
    conv => lhs;rw [hc,←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc _ U Uᴴ,
      mul_eq_one_comm.mp hu,Matrix.mul_one,Matrix.mul_assoc _ P P,h.idem]
    exact hc.symm
  have hd (i : ι) : d i=0 ∨ d i=1 := by
    rw [diagonal_mul_diagonal] at hid
    have hm := congrArg (fun M => M i i) hid
    simp only [diagonal_apply_eq] at hm
    by_cases hh : d i=0
    · exact Or.inl hh
    exact Or.inr (mul_left_cancel₀ hh (hm.trans (mul_one _).symm))
  let K := {i : ι // d i=1}
  let W : Matrix ι K ℂ := of fun i k => if i=k.val then 1 else 0
  have h1 : Wᴴ*W=1 := by
    ext i j
    rw [Matrix.mul_apply,sum_eq_single i.val]
    · by_cases he : i=j
      · subst j;simp [W]
      have hv : i.val ≠ j.val := fun h => he (Subtype.ext h)
      simp [W,hv,he]
    · intro k _ hk;simp [W,hk]
    simp
  have h2 : W*Wᴴ=diagonal d := by
    ext i j
    rw [Matrix.mul_apply,diagonal_apply]
    rcases hd i with hi|hi
    · rw [sum_eq_zero (fun k _ => ?_),hi];simp
      have hv : i≠ k.val := by intro h;rw [h,k.property] at hi;exact one_ne_zero hi
      simp [W,hv]
    let k : K := ⟨i,hi⟩
    rw [sum_eq_single k]
    · by_cases he : i=j
      · subst j;simp [W,k,hi]
      simp [W,k,he,Ne.symm he]
    · intro l _ hl
      have hv : i ≠ l.val := fun h => hl (Subtype.ext h.symm)
      simp [W,hv]
    simp
  refine ⟨K,inferInstance,inferInstance,Wᴴ * Uᴴ,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose,
      ←Matrix.mul_assoc,Matrix.mul_assoc Wᴴ,hu,Matrix.mul_one,h1]
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose,
    ←Matrix.mul_assoc,Matrix.mul_assoc U W,h2,←he]


end Paley

end ManovaMoments
