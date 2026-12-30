module

public import Proofs.HaarMotion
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

def rest (u : E) := (ℝ ∙ u)ᗮ
def cut (u : E) := (rest u).orthogonalProjectionOnto

theorem cut_val (hu : ‖u‖=1) (x : E) :
    (cut u x : E) = x-⟪u,x⟫ • u := by
  change (ℝ ∙ u)ᗮ.starProjection x = _
  rw [Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ hu]

theorem cut_inner (hu : ‖u‖=1) (x y : E) :
    ⟪cut u x,cut u y⟫ = ⟪x,y⟫-⟪u,x⟫*⟪u,y⟫ := by
  rw [cut,(rest u).inner_orthogonalProjectionOnto_eq_of_mem_right]
  change ⟪x,(cut u y:E)⟫ = _
  rw [cut_val hu,inner_sub_right,real_inner_smul_right,real_inner_comm x u,mul_comm]

theorem cut_norm (hu : ‖u‖=1) (x : E) :
    ‖cut u x‖^2 = ‖x‖^2-⟪u,x⟫^2 := by
  simpa [sq] using cut_inner hu x x

theorem rest_dim (hu : ‖u‖=1) : finrank ℝ (rest u) + 1 = finrank ℝ E := by
  have hh := (ℝ ∙ u).finrank_add_finrank_orthogonal
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu];norm_num)
  rw [finrank_span_singleton hn,add_comm] at hh
  exact hh

theorem cut_rank (hu : ‖u‖=1) (hu' : u ∈ A) :
    finrank ℝ (A.map (cut u).toLinearMap) + 1 ≤ finrank ℝ A := by
  let f := (cut u).toLinearMap.comp A.subtype
  have hm := f.finrank_range_add_finrank_ker
  have hn : (⟨u,hu'⟩:A) ≠ 0 := by
    intro he
    have hh := congrArg (fun x : A => (x:E)) he
    change u = 0 at hh
    simp [hh] at hu
  have hv : (ℝ ∙ (⟨u,hu'⟩:A)) ≤ LinearMap.ker f := by
    refine (Submodule.span_singleton_le_iff_mem ..).mpr ?_
    exact Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero (𝕜:=ℝ) u
  have he := Submodule.finrank_mono hv
  rw [finrank_span_singleton hn] at he
  have hw : LinearMap.range f = A.map (cut u).toLinearMap := by
    unfold f;rw [LinearMap.range_comp,Submodule.range_subtype]
  rw [hw] at hm
  omega

end Haar

end ManovaMoments
