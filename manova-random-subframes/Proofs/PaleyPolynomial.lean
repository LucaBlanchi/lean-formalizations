module

public import Proofs.PaleyPalette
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

def transformed (Q : Mat ι) (x : ℝ) :=
  (1-((x:ℂ)/Fintype.card ι) • (entrySquare Q - 1)).det

def u (x : ℝ) := 1+x/21
def coeff := (3200:ℝ)/42^3
def D (s x : ℝ) := (u x)^39 * ((u x)^2*(u x-x)+coeff*s*x^3)

theorem base_expression (hs : s ∈ Set.Icc (0:ℝ) 1) (hx : 0 ≤ x) :
    transformed (rotated (curve s)) x = D s x := by
  let Q := rotated (curve s)
  let A := palette (curve s)
  let c : ℂ := (x:ℂ)/42
  let a : ℂ := u x
  have ha : a ≠ 0 := by
    have hh : 0 < u x := by unfold u;positivity
    unfold a;exact_mod_cast hh.ne'
  have hg : a=1+c+c := by unfold a c u;push_cast;ring
  have he : 1-c • (entrySquare Q-1) =
      a • ((1:Mat J)+incidence*((-(c/a)) • (A*incidenceᴴ))) := by
    have ht : entrySquare Q-1 = incidence*A*incidenceᴴ-1-1 := by
      rw [←show entrySquare Q+1=incidence*A*incidenceᴴ from entry_reduced (curve_unit hs)]
      abel
    rw [ht,Matrix.mul_smul,smul_add,smul_smul,mul_neg,mul_div_cancel₀ _ ha,
      ←Matrix.mul_assoc,smul_sub,smul_sub,hg,add_smul,add_smul,one_smul,neg_smul]
    abel
  rw [transformed,order]
  norm_num only [Nat.cast_ofNat]
  change (1-c • (entrySquare Q-1)).det = _
  rw [he,det_smul,order,det_one_add_mul_comm,Matrix.smul_mul,Matrix.mul_assoc,incidence_product,
    neg_smul,←sub_eq_add_neg,show A = palette (curve s) from rfl,small_det hs]
  unfold D coeff c a
  push_cast
  have hn : (u x:ℂ) ≠ 0 := ha
  field_simp

theorem u_pos (hx : 0 ≤ x) : 0 < u x := by unfold u;positivity

theorem coeff_pos : 0 < coeff := by unfold coeff;positivity

theorem D_pos (hs : 0 ≤ s) (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 < D s x := by
  have hu := u_pos hx.1
  have hv : 0 < u x-x := by unfold u;linarith [hx.2]
  have hc := coeff_pos
  have := hx.1
  unfold D;positivity


end Paley

end ManovaMoments
