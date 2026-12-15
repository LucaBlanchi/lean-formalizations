module

public import Matrices.SectionBallBound
public import Matrices.HyperplaneCovolume
public import Matrices.Shortest

@[expose] public section


namespace Matrices
open Submodule Module MeasureTheory Metric
noncomputable section

def orthogonalBallCost (n : ℕ) : ℝ :=
  (1+cellHeightCost (n-1))^(n-1) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin (n-1))) 1)

theorem primitive_orthogonal_ball_bound {n : ℕ} (w : Fin n → ℤ) (hw : PrimitiveVector w)
    {R : ℝ} (hR : 0 ≤ R) (hH : ‖euclideanIntVector w‖ ≤ R)
    (V : Finset (Fin n → ℤ))
    (hv : ∀ v ∈ V, dotProduct w v = 0 ∧ ‖euclideanIntVector v‖ ≤ R) :
    (V.card:ℝ) ≤ orthogonalBallCost n * R^(n-1) / ‖euclideanIntVector w‖ := by
  classical
  let P := integerHyperplane w
  let S := {x : euclideanSpan P | x ∈ euclideanSection P ∧ ‖x‖ ≤ R}
  have hf : S.Finite := finite_lattice_ball (euclideanSection P) R
  let : Fintype S := hf.fintype
  have hmem (v) (h : v ∈ V) : euclideanIntVector v ∈ euclideanSpan P := by
    rw [hw.real_hyperplane]
    apply (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
    rw [inner_integer_vector]
    simp only [euclideanIntVector_apply]
    have he := (hv v h).1
    change (∑ i,w i*v i)=0 at he
    exact_mod_cast he
  let F : V → S := fun v => ⟨⟨euclideanIntVector v.val,hmem _ v.property⟩,
    ⟨mem_euclideanIntegerLattice_iff_vector.mpr ⟨v.val,rfl⟩,(hv _ v.property).2⟩⟩
  have hi : Function.Injective F := by
    intro v z he
    apply Subtype.ext
    ext i
    have he' := congrArg (fun x : S => x.val.val i) he
    exact Int.cast_injective (α := ℝ) (by simpa only [F,euclideanIntVector_apply] using he')
  have hS : Fintype.card S = S.ncard := (Nat.card_eq_fintype_card (α := S)).symm.trans (Nat.card_coe_set_eq S)
  have hb : (V.card:ℝ) ≤ S.ncard := by
    simpa only [Fintype.card_coe,hS] using
      (Nat.cast_le (α := ℝ)).mpr (Fintype.card_le_of_injective F hi)
  have hu := section_ball_bound P hw.hyperplane_finrank hR (hw.hyperplane_height.symm ▸ hH)
  change (S.ncard:ℝ) ≤ _ at hu
  rw [hw.hyperplane_height,mul_pow] at hu
  refine hb.trans (hu.trans_eq ?_)
  unfold orthogonalBallCost
  ring

end
end Matrices
