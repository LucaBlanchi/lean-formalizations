module

public import Matrices.PrescribedLabels
public import Matrices.PrescribedLayerOrbital

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module Polynomial
noncomputable section

def rootIndices {p : ℚ[X]} [Fact (Irreducible p)] (hm : p.Monic) (a : ℕ) :
    Fin (p.natDegree * a) ≃ Fin a × FiniteIndex (AdjoinRoot p) :=
  Fintype.equivOfCardEq (by
    change Fintype.card (Fin (p.natDegree * a)) =
      Fintype.card (Fin a × Fin (finrank ℚ (AdjoinRoot p)))
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      (AdjoinRoot.powerBasis hm.ne_zero).finrank,mul_comm]
    rfl)

def standardRoot {p : ℚ[X]} [Fact (Irreducible p)] (hm : p.Monic) (a : ℕ) :
    Matrix (Fin (p.natDegree * a)) (Fin (p.natDegree * a)) ℚ :=
  let u := rationalCoords (rootIndices hm a)
  restrictEntries u u (AdjoinRoot.root p • (1 : Matrix (Fin a) (Fin a) (AdjoinRoot p)))

theorem standardRoot_apply {p : ℚ[X]} [Fact (Irreducible p)] (hm : p.Monic) (a : ℕ)
    (x : Fin (p.natDegree * a) → ℚ) :
    rationalCoords (rootIndices hm a) (standardRoot hm a *ᵥ x) =
      AdjoinRoot.root p • rationalCoords (rootIndices hm a) x := by
  unfold standardRoot
  rw [restrictEntries_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]

namespace Factors
variable {n r : ℕ} (F : Factors n r) (w : Columns n r)
    (s : Fin (countActive w))

def standardBlock : Matrix (Fin (F.dims w s)) (Fin (F.dims w s)) ℚ :=
  letI : Fact (Irreducible (F.p (primary w s))) := ⟨F.irred _⟩
  standardRoot (F.monic (primary w s)) (length w s)

theorem slice_equiv (A : Mat n) (hw : F.profile A = w) :
    ∃ e : F.Layer A (primary w s) (depth w s) ≃ₗ[ℚ] (Fin (F.dims w s) → ℚ),
      ∀ x,e (A.toLin'.restrict (columnLayer_invariant A.toLin' (F.p (primary w s))
        (depth w s).val) x) = F.standardBlock w s *ᵥ e x := by
  let i := primary w s
  let j := depth w s
  let : Fact (Irreducible (F.p i)) := ⟨F.irred _⟩
  have hw' : primaryColumn A.toLin' (F.p i) j.val = length w s :=
    congrFun (congrFun hw i) j
  have hu := layer_coordinates A.toLin' (F.p i) (F.monic i) j.val
  dsimp only at hu
  rw [hw'] at hu
  obtain ⟨v,hv⟩ := hu
  let t := rationalCoords (rootIndices (F.monic i) (length w s))
  refine ⟨v.trans t.symm,fun x => ?_⟩
  apply t.injective
  change t (t.symm (v _)) = t (standardRoot (F.monic i) _ *ᵥ t.symm (v x))
  rw [LinearEquiv.apply_symm_apply,hv,standardRoot_apply]
  rw [show rationalCoords (rootIndices (F.monic i) (length w s)) = t from rfl,LinearEquiv.apply_symm_apply]

end Factors
end
end Matrices.Prescribed
