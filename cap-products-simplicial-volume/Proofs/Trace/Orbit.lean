module

public import Proofs.Trace.Base
import Mathlib.Analysis.Normed.Operator.Extend

/-! Embedding the cyclic representation by preservation of vector states. -/
@[expose] public noncomputable section
namespace CapVolume.Trace
open Finset
open scoped ENNReal InnerProductSpace Classical

universe u
variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {ξ : H} {η : K}
  {m n k : ℕ} {D : Type u} [Ring D]


def orbit (A : VonNeumannAlgebra H) (ξ : H) : Alg A →ₗ[ℂ] H where
  toFun a := a.val ξ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_inner (a : Alg A) (ξ : H) :
    ‖a.val ξ‖ ^ 2 = (⟪ξ,(star a * a).val ξ⟫_ℂ).re := by
  change _ = (⟪ξ,star a.val (a.val ξ)⟫_ℂ).re
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _

theorem intertwiner {f : Alg A →⋆ₐ[ℂ] Alg B} (h : Preserves f ξ η) :
    ∃ T : H →ₗᵢ[ℂ] K, T ξ = η ∧ ∀ (a : Alg A) (z : H), T (a.val z) = (f a).val (T z) := by
  let e := orbit A ξ
  let g := (orbit B η).comp f.toAlgHom.toLinearMap
  have hd : DenseRange e := h.1
  have hn : ∀ a, ‖g a‖ = ‖e a‖ := by
    intro a
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(f a).val η‖ ^ 2 = ‖a.val ξ‖ ^ 2
    rw [norm_inner,norm_inner,← map_star,← map_mul,h.2.2]
  let T := g.extendOfIsometry hd hn
  have ho (a : Alg A) : T (a.val ξ) = (f a).val η := g.extendOfIsometry_eq hd hn a
  refine ⟨T,by simpa using ho 1,?_⟩
  intro a z
  refine hd.induction_on z (isClosed_eq (T.continuous.comp a.val.continuous)
    ((f a).val.continuous.comp T.continuous)) ?_
  intro b
  change T ((a * b).val ξ) = (f a).val (T (b.val ξ))
  rw [ho,ho,map_mul]
  rfl

end CapVolume.Trace
