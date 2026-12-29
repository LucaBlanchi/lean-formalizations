module

public import Proofs.FourthMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Mat ι} {u e s : ℝ}

def edgeSpeed (P : Mat ι) (s u e : ℝ) (b : Bits ι) (i j : ι) :=
  if i=j then 0 else tangent4 (Y P u b i j) (evolve P s u e b i j)

def offSpeed (P : Mat ι) (s u e : ℝ) (b : Bits ι) := ∑ i, ∑ j, edgeSpeed P s u e b i j

omit [DecidableEq ι] in
theorem tangent_sum (z w : ℂ) (v : ι → ℂ) (q : ℝ) :
    q*tangent4 z w + ∑ k, tangent4 z (v k) =
    tangent4 z ((q:ℂ)*w+∑ k, v k) := by
  unfold tangent4
  rw [inner_add_right,←Complex.real_smul,real_inner_smul_right,inner_sum]
  simp only [←Finset.mul_sum]
  ring

theorem updates_sum (f : ι → Bits ι → ℝ) (b : Bits ι) :
    ∑ i, updates (f i) b = updates (fun c => ∑ i, f i c) b := by
  unfold updates
  rw [sum_comm]
  simp only [sum_sub_distrib]

namespace Projection
variable (h : Projection P) (hu : 0 ≤ u) (he : 0 ≤ e)
include h hu he

theorem edge_flow (hs : s < 1) (b : Bits ι) (i j : ι) :
    (1-s)*edgeSpeed P s u e b i j + updates (fun c => edgeCost (Y P u c) i j) b ≤
      2*edgeCost (Y P u b) i j + 2*‖residue (Y P u b) u e b i j‖^2 +
      jumpCost u*∑ k, triangle (Y P u b) i j k := by
  unfold edgeSpeed updates edgeCost
  by_cases hij : i=j
  · simp only [hij,ite_true,mul_zero,sub_zero,sum_const_zero,add_zero,zero_add]
    have hm := sum_nonneg (s:=univ) (fun k _ => triangle_pos (Y P u b) j j k)
    unfold jumpCost; positivity
  simp only [ite_eq_right hij]
  have hk := sum_le_sum (s:=univ) fun k _ => h.alter4 hu b k i j hij
  rw [sum_add_distrib,←Finset.mul_sum] at hk
  apply (add_le_add le_rfl hk).trans
  rw [←add_assoc,tangent_sum,h.transport_y hu hs]
  exact add_le_add (flow_linear (h.y_bound hu b i j) (beta_ge hu he) _) le_rfl

theorem off_flow (hs : s < 1) (b : Bits ι) :
    (1-s)*offSpeed P s u e b + updates (fun c => offFourth (Y P u c)) b ≤
      (2+3*jumpCost u)*offFourth (Y P u b)+2*u^4*defect (Y P u b) e b := by
  have hh := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => h.edge_flow hu he hs b i j
  simp only [sum_add_distrib,←Finset.mul_sum] at hh
  have he' : ∑ i, ∑ j, updates (fun c => edgeCost (Y P u c) i j) b =
      updates (fun c => offFourth (Y P u c)) b := by
    simp_rw [updates_sum]
    rfl
  rw [he'] at hh
  refine hh.trans ?_
  unfold edgeCost
  have ht := mul_le_mul_of_nonneg_left (h.triangles hu b) (show 0 ≤ jumpCost u by unfold jumpCost;positivity)
  have hc := h.residue_fro hu he b
  unfold offFourth at *
  unfold fro at hc
  linarith

end Projection
end ManovaMoments
