module

public import Proofs.HaarAlignment
public import Proofs.HaarEvent
public import Proofs.HaarLift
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

variable {g h : ℝ}

theorem split_inner (T : Rot E) (hu : ‖u‖=1) (U : Rot (rest u)) (x y : E) :
    ⟪act (T*lift (rest u) U⁻¹) x,y⟫ =
      ⟪u,x⟫*⟪act T u,y⟫ + ⟪act U (cut u (act T⁻¹ y)), cut u x⟫ := by
  rw [act_mul,act_adj T,act_adj T]
  change ⟪extend (rest u) U⁻¹ x,act T⁻¹ y⟫ = _
  rw [extend_apply,inner_add_left,←(rest u).inner_orthogonalProjectionOnto_eq_of_mem_left,
    act_adj,inv_inv,Submodule.starProjection_apply]
  change ⟪cut u x,act U (cut u (act T⁻¹ y))⟫ + ⟪x-(cut u x:E),act T⁻¹ y⟫ = _
  rw [cut_val hu,sub_sub_cancel,real_inner_smul_left,real_inner_comm,add_comm]

theorem split_fail (T : Rot E) (hu : ‖u‖=1) (U : Rot (rest u))
    (w : rest u) (hw : ‖along T u B‖ • w = along T u B)
    (he : energy B (act T u) ≤ d) (hd : d<1) (hL : 0 < L)
    (hg : 0 < g) (hh : h ≤ 1) (hd' : 0 < d)
    (hc : d ≤ L^2*g*(1-h*(1-d))) (hf : T*lift (rest u) U⁻¹ ∈ fail A B u L g) :
    U ∈ fail (target T u B) (A.map (cut u).toLinearMap) w L h := by
  obtain ⟨x,hx,y,hy,hs⟩ := hf
  refine ⟨_,target_mem T u hy,_,⟨x,hx,rfl⟩,?_⟩
  have hp := payment hL hg hh hd' hc (axis_allow T hu hy w hw he hd) ⟪u,x⟫
  rw [split_inner T hu] at hs
  change L*(‖cut u (act T⁻¹ y)‖^2+(h-1)*⟪w,cut u (act T⁻¹ y)⟫^2 + ‖cut u x‖^2) <
    2*⟪act U (cut u (act T⁻¹ y)),cut u x⟫
  rw [cut_norm hu,cut_norm hu,norm_act,←act_adj]
  linarith only [hs,hp]


end Haar

end ManovaMoments
