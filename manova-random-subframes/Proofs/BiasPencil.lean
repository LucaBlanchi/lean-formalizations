module

public import Proofs.BiasKernel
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

theorem source (h : Projection P) : centreInv P γ * off γ P = (scale γ:ℂ) • (1:Mat ι) := by
  simp only [centreInv,mirror,off,scale,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sub,
    Complex.ofReal_one,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,h.idem]
  module

theorem source_times (h : Projection P) (p : ℝ) (u : ℂ) (b : Bits ι) :
    centreInv P γ * pencil (off γ P) p u b = kernel P γ p u b := by
  rw [pencil,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,←Matrix.mul_assoc,source (γ:=γ) h,
    Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_comm u,kernel]

theorem Regular.pencil_unit (h : Regular P γ p z C) (hf : Flat γ P) (b : Bits ι) :
    IsUnit (pencil (off γ P) p z b) :=
  isUnit_of_mul_isUnit_right (show IsUnit (centreInv P γ * pencil (off γ P) p z b) by
    rw [source_times (γ:=γ) (P:=P) ⟨hf.1,hf.2.1⟩]; exact h.unit b)

theorem Regular.core_formula (h : Regular P γ p z C) (hf : Flat γ P) (b : Bits ι) :
    core P γ p z b = (pencil (off γ P) p z b)⁻¹ * (z • off γ P) := by
  have hh : (kernel P γ p z b)⁻¹*centreInv P γ = (pencil (off γ P) p z b)⁻¹ := by
    apply Eq.symm
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc,source_times (γ:=γ) (P:=P) ⟨hf.1,hf.2.1⟩,unit_left (h.unit _)]
  rw [←hh,Matrix.mul_assoc,Matrix.mul_smul,source (γ:=γ) (P:=P) ⟨hf.1,hf.2.1⟩,smul_smul,mul_comm z,Matrix.mul_smul,
    Matrix.mul_one,core]

theorem Regular.core_initial (h : Regular P γ 0 z C) (hf : Flat γ P) :
    core P γ 0 z (fun _ => false) = z • off γ P := by
  have hd : mask 0 (fun _ : ι => false) = 0 := by simp [mask,bit]
  rw [h.core_formula hf,pencil,hd];simp

theorem track_end (hq : p < 1) (t : ℝ) : track p t p = t := by
  rw [track,div_self (sub_pos.mpr hq).ne',mul_one]

theorem Box.terminal (h : Box a γ p t) (hf : Flat γ P) (hz : z ∈ tube a) :
    Regular P γ p (t*z) (ceiling a) := by
  simpa only [track_end h.q] using h.regular hf ⟨h.prob.le, le_rfl⟩ hz

end Bias

end ManovaMoments
