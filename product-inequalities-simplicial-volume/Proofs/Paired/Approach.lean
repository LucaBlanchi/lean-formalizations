module
public import Proofs.Matching

@[expose] public noncomputable section
namespace ProductVolume.Singular.Paired
open Function
open scoped Classical

open Finset

/-- Rationalize a finite collection of strict inequalities while keeping
every rational linear identity. -/
theorem rationalize {I : Type*} [Fintype I] (x : I → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ i, 0 < f (x i) := by
  let B := Module.Free.chooseBasis ℚ ℝ
  let J := Module.Free.ChooseBasisIndex ℚ ℝ
  let U (i : I) := {y : J → ℝ | 0 < (B.constr ℚ y) (x i)}
  have ho : IsOpen (⋂ i, U i) := by
    refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
    simp only [Module.Basis.constr_apply,Finsupp.sum,Rat.smul_def]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply _)
  have he : (⋂ i, U i).Nonempty := by
    refine ⟨B,Set.mem_iInter.mpr ?_⟩
    intro i
    change 0 < (B.constr ℚ (fun j => (LinearMap.id : ℝ →ₗ[ℚ] ℝ) (B j))) (x i)
    rw [Module.Basis.constr_self]
    exact hx i
  have hd : DenseRange (fun y : J → ℚ => fun j => (y j : ℝ)) :=
    DenseRange.piMap (X := fun _ : J => ℚ) (Y := fun _ => ℝ)
      (f := fun _ => Rat.cast) fun _ => Rat.denseRange_cast
  obtain ⟨y,hy⟩ := hd.exists_mem_open ho he
  refine ⟨B.constr ℚ y,fun i => ?_⟩
  have h : 0 < (B.constr ℚ (fun j => (y j : ℝ))) (x i) := Set.mem_iInter.mp hy i
  rw [← Rat.cast_pos (K := ℝ)]
  simpa only [Module.Basis.constr_apply,Finsupp.sum,Rat.smul_def,Rat.cast_sum,
    Rat.cast_mul,Rat.cast_id] using h

end ProductVolume.Singular.Paired
