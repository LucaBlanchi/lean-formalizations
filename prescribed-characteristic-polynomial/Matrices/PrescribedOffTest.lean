module

public import Matrices.AdelicAdditivePhysicalBlock
public import Matrices.PrescribedBlockTest
public import Matrices.BlockUnipotentDiagonal

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {r : ℕ} (m : Fin r → ℕ)

theorem upper_test_map {K : Type} [CommRing K] (φ : RatA →+* K)
    (ψ : ℚ →+* K) (hp : ∀ x,φ (algebraMap ℚ RatA x) = ψ x)
    (M : BMat m) (d : BlockGL m K) (u : blockUnipotent m RatA) (i j : Fin r) :
    let G := blockGL m d * (unipotentMap m φ u⁻¹).val
    unpackBlock (G.val * M.map ψ * G.inv) i j =
      (d i).val * (upperConj (mapBlocks (algebraMap ℚ RatA) (unpackBlock M)) u i j).map φ *
        (d j).inv := by
  let D := fun i => (d i).val
  let E := fun i => (d i).inv
  let Z := u.val.inv.map φ * M.map ψ * u.val.val.map φ
  have he : blockDiagonal' D * Z * blockDiagonal' E =
      flattenBlock (fun i j => D i * unpackBlock Z i j * E j) := by
    exact (congrArg (· * blockDiagonal' E) (blockDiagonal_left_general m D (unpackBlock Z))).trans
      (blockDiagonal_right_general m E _)
  have hc : (M.map (algebraMap ℚ RatA)).map φ = M.map ψ := by
    ext a b;exact hp _
  change unpackBlock (blockDiagonal' D * u.val.inv.map φ * M.map ψ *
    (u.val.val.map φ * blockDiagonal' E)) i j =
      D i * unpackBlock ((u.val.inv * M.map (algebraMap ℚ RatA) * u.val.val).map φ) i j * E j
  rw [Matrix.map_mul,Matrix.map_mul,hc,← Matrix.mul_assoc,
    Matrix.mul_assoc (blockDiagonal' D), Matrix.mul_assoc (blockDiagonal' D),he]
  rfl

theorem upper_test_one (M : BMat m) (g : Layers m) (u : blockUnipotent m RatA)
    {T : ℝ} (ht : AmbientTest T M (parAmbient m g u⁻¹)) (i j : Fin r) :
    physicalBlock (g i) (g j) T
      (upperConj (mapBlocks (algebraMap ℚ RatA) (unpackBlock M)) u i j) = 1 := by
  apply physicalBlock_one
  · rw [← upper_test_map m ratArch (algebraMap ℚ ℝ) ratArch_principal M
      (fun i => (g i).1) u i j]
    exact (frob_block_le _ i j).trans ht.1
  rw [← upper_test_map m ratFinite (algebraMap ℚ (FinRing ℚ)) (fun _ => rfl) M
    (fun i => (g i).2) u i j]
  exact fun a b => ht.2 ⟨i,a⟩ ⟨j,b⟩

end
end Matrices.Prescribed
