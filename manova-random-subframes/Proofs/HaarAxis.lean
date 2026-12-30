module

public import Proofs.HaarCut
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

def along (T : Rot E) (u : E) (B : Submodule ℝ E) :=
  cut u (act T⁻¹ (B.starProjection (act T u)))

def target (T : Rot E) (u : E) (B : Submodule ℝ E) :=
  B.map ((cut u).toLinearMap.comp (T⁻¹).val.toLinearMap)

theorem target_mem (T : Rot E) (u : E) (hy : y ∈ B) :
    cut u (act T⁻¹ y) ∈ target T u B := ⟨y,hy,rfl⟩

theorem along_mem (T : Rot E) (u : E) (B : Submodule ℝ E) :
    along T u B ∈ target T u B :=
  target_mem T u (B.orthogonalProjectionOnto (act T u)).2

theorem axis_inner (T : Rot E) (hu : ‖u‖=1) (hy : y ∈ B) :
    ⟪along T u B,cut u (act T⁻¹ y)⟫ =
      (1-energy B (act T u))*⟪act T u,y⟫ := by
  have hh : ⟪act T u,B.starProjection (act T u)⟫ = energy B (act T u) := by
    have he := projected_inner (B.orthogonalProjectionOnto (act T u)).2 (act T u)
    change ⟪B.starProjection (act T u),B.starProjection (act T u)⟫ =
      ⟪B.starProjection (act T u),act T u⟫ at he
    rw [real_inner_comm,←he,real_inner_self_eq_norm_sq,energy]
  rw [along,cut_inner hu,inner_act,←act_adj,←act_adj T u y,hh,B.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hy]
  ring

theorem axis_sq (T : Rot E) (hu : ‖u‖=1) (B : Submodule ℝ E) :
    ‖along T u B‖^2 = (1-energy B (act T u))*energy B (act T u) := by
  have hh := axis_inner T hu (B.orthogonalProjectionOnto (act T u)).2
  have he := projected_inner (B.orthogonalProjectionOnto (act T u)).2 (act T u)
  change ⟪B.starProjection (act T u),B.starProjection (act T u)⟫ =
    ⟪B.starProjection (act T u),act T u⟫ at he
  change ⟪along T u B,along T u B⟫ = _ * ⟪act T u,B.starProjection (act T u)⟫ at hh
  rwa [real_inner_self_eq_norm_sq,real_inner_comm,←he,real_inner_self_eq_norm_sq] at hh

end Haar

end ManovaMoments
