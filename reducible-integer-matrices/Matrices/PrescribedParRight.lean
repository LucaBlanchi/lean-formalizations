module

public import Matrices.PrescribedParAmbient
public import Matrices.AdelicUnipotentDiagonal

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {r : ℕ} (m : Fin r → ℕ)

theorem map_blockGL {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (d : BlockGL m K) :
    GeneralLinearGroup.map φ (blockGL m d) =
      blockGL m (fun i => GeneralLinearGroup.map φ (d i)) := by
  apply Units.ext
  ext ⟨i,a⟩ ⟨j,b⟩
  change φ (blockDiagonal' (fun s => (d s).val) ⟨i,a⟩ ⟨j,b⟩) =
    blockDiagonal' (fun s => (d s).val.map φ) ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i=j
  · subst j; simp
  rw [blockDiagonal'_apply_ne _ _ _ h,blockDiagonal'_apply_ne _ _ _ h,map_zero]

theorem parAmbient_diag (g : Layers m) (u : blockUnipotent m RatA)
    (d : BlockGL m ℚ) :
    parAmbient m (g * fun i => layerPrincipal _ (d i)) (adelicUnipotentDiagonal ℚ m d u) =
      parAmbient m g u * ambientPrincipal _ (blockGL m d) := by
  let D := fun i => principalGLMap (𝓞 ℚ) ℚ (m i) (d i)
  have he (K : Type) [CommRing K] (φ : RatA →+* K) (ψ : ℚ →+* K)
      (hp : ∀ a : ℚ,φ (algebraMap ℚ RatA a) = ψ a)
      (H : BlockGL m K) :
      blockGL m (H * fun i => GeneralLinearGroup.map ψ (d i)) *
        (unipotentMap m φ (adelicUnipotentDiagonal ℚ m d u)).val =
        blockGL m H * (unipotentMap m φ u).val * GeneralLinearGroup.map ψ (blockGL m d) := by
    have hh : GeneralLinearGroup.map φ (blockGL m D) = GeneralLinearGroup.map ψ (blockGL m d) := by
      rw [map_blockGL,map_blockGL]
      congr 1
      funext i
      apply Units.ext
      ext a b
      exact hp _
    change _ * GeneralLinearGroup.map φ (adelicUnipotentDiagonal ℚ m d u).val = _
    rw [adelicUnipotentDiagonal_actual,map_mul,map_mul,map_mul,map_inv,hh]
    rw [map_blockGL m ψ]
    rw [mul_assoc,mul_assoc (_⁻¹) _ _,mul_inv_cancel_left,← mul_assoc]
    rfl
  exact Prod.ext (he ℝ ratArch (algebraMap ℚ ℝ) ratArch_principal (fun i => (g i).1))
    (he (FinRing ℚ) ratFinite (algebraMap ℚ (FinRing ℚ)) (fun _ => rfl) (fun i => (g i).2))

theorem parAmbient_upper (g : Layers m) (u : blockUnipotent m RatA)
    (v : blockUnipotent m ℚ) :
    parAmbient m g (u * unipotentMap m (algebraMap ℚ RatA) v) =
      parAmbient m g u * ambientPrincipal _ v.val := by
  have he : (unipotentMap m ratArch (unipotentMap m (algebraMap ℚ RatA) v)).val =
      GeneralLinearGroup.map (algebraMap ℚ ℝ) v.val := by
    apply Units.ext
    ext i j
    exact ratArch_principal _
  unfold parAmbient
  simp only [map_mul,Subgroup.coe_mul,he,← mul_assoc]
  rfl

end
end Matrices.Prescribed
