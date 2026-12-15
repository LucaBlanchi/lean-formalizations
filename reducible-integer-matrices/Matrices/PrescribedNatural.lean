module

public import Matrices.PrescribedProjection
public import Matrices.PrescribedIntertwiner

@[expose] public section

namespace Matrices.Prescribed

open Matrix Polynomial Module

variable {K ι κ ρ : Type*} [Field K] [Fintype ι] [Fintype κ] [Fintype ρ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
    {B : Matrix ι ι K} {C : Matrix κ κ K} {D : Matrix ρ ρ K}
    {f : K[X]} (hf : f.Separable)
    (hB : aeval B f = 0) (hC : aeval C f = 0) (hD : aeval D f = 0)

theorem projection_characterization {Z V : Matrix ι κ K}
    (hv : V * C = B * V) (hw : Z - V ∈ LinearMap.range (sylvester B C)) :
    interProjection hf hB hC Z = V := by
  let L := interProjection hf hB hC
  have he : L (Z - V) = 0 :=
    (Submodule.projection_apply_eq_zero_iff (sylvester_complement hf hB hC).symm).mpr hw
  have hu : L V = V :=
    (Submodule.projection_eq_self_iff (sylvester_complement hf hB hC).symm V).mpr
      (sub_eq_zero.mpr hv)
  rw [map_sub,hu] at he
  exact sub_eq_zero.mp he

theorem projection_left {U : Matrix ι κ K} (hu : U * C = B * U)
    (Y : Matrix κ ρ K) :
    interProjection hf hB hD (U * Y) = U * interProjection hf hC hD Y := by
  apply projection_characterization
  · rw [Matrix.mul_assoc,interProjection_commutes hf hC hD,← Matrix.mul_assoc,
      hu,Matrix.mul_assoc]
  obtain ⟨X,hX⟩ := Submodule.sub_projection_mem (sylvester_complement hf hC hD).symm Y
  change X*D-C*X = Y-interProjection hf hC hD Y at hX
  refine ⟨U*X,?_⟩
  change U*X*D-B*(U*X) = _
  rw [← Matrix.mul_sub,← hX,Matrix.mul_sub,Matrix.mul_assoc,
      ← Matrix.mul_assoc U C,hu,Matrix.mul_assoc B]

theorem projection_right (Y : Matrix ι κ K) {U : Matrix κ ρ K} (hu : U * D = C * U) :
    interProjection hf hB hD (Y * U) = interProjection hf hB hC Y * U := by
  apply projection_characterization
  · rw [Matrix.mul_assoc,hu,← Matrix.mul_assoc,interProjection_commutes hf hB hC,
      Matrix.mul_assoc]
  obtain ⟨X,hX⟩ := Submodule.sub_projection_mem (sylvester_complement hf hB hC).symm Y
  change X*C-B*X = Y-interProjection hf hB hC Y at hX
  refine ⟨X*U,?_⟩
  change X*U*D-B*(X*U) = _
  rw [← Matrix.sub_mul,← hX,Matrix.sub_mul,Matrix.mul_assoc,hu,Matrix.mul_assoc,Matrix.mul_assoc]

omit [DecidableEq ι] [Fintype ι] in
theorem restrictEntries_mul {E : Type*} [Field E] [Algebra K E] {a b c : ℕ}
    (u : (ι → K) ≃ₗ[K] (Fin a → E)) (v : (κ → K) ≃ₗ[K] (Fin b → E))
    (w : (ρ → K) ≃ₗ[K] (Fin c → E)) (M : Matrix (Fin a) (Fin b) E)
    (N : Matrix (Fin b) (Fin c) E) :
    restrictEntries u w (M*N) = restrictEntries u v M * restrictEntries v w N := by
  apply Matrix.mulVec_injective
  funext x
  apply u.injective
  simp only [← mulVec_mulVec,restrictEntries_mulVec]

end Matrices.Prescribed
