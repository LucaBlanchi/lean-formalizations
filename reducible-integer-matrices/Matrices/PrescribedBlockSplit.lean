module

public import Matrices.PrescribedParSplit
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace Matrices.Prescribed
open Matrix
noncomputable section

def glReindex {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommRing K] (e : ι ≃ κ) : GL ι K →* GL κ K :=
  Units.map (Matrix.reindexRingEquiv K e).toMonoidHom

variable {r : ℕ} (m : Fin r → ℕ)

theorem ambient_split (η : GL (BlockIndex m) ℚ) :
    ∃ (γ : GL (BlockIndex m) ℤ) (d : BlockGL m ℚ) (u : blockUnipotent m ℚ),
      η = GeneralLinearGroup.map (Int.castRingHom ℚ) γ * (blockGL m d * u.val) := by
  let e := orderedBlockIndex m
  obtain ⟨γ,p,_,he,hp⟩ := integral_flag_split m (glReindex e η)
  let q := glReindex e.symm p
  have ht : q.val.BlockTriangular Sigma.fst := by
    intro i j h
    change p.val (e i) (e j) = 0
    exact hp _ _ (by simpa [e,flagLevel] using h)
  obtain ⟨d,u,hd⟩ := block_split m q ht
  refine ⟨glReindex e.symm γ,d,u,?_⟩
  have hi : glReindex e.symm (glReindex e η) = η := by
    apply Units.ext
    ext i j
    change η.val (e.symm (e i)) (e.symm (e j)) = _
    simp
  rw [← hd,← hi,he,map_mul]
  rfl

end
end Matrices.Prescribed
