module

public import Matrices.PrescribedLayers
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace Matrices.Prescribed

open Module Polynomial

theorem power_coordinates {K E V : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {a : ℕ}
    (t : PowerBasis K E) (B : Module.End K V) (hb : aeval B (minpoly K t.gen) = 0)
    (hd : finrank K V = t.dim * a) :
    ∃ u : V ≃ₗ[K] (Fin a → E),∀ x,u (B x) = t.gen • u x := by
  let ρ := t.lift B hb
  let : Module E V := Module.compHom V ρ.toRingHom
  let : IsScalarTower K E V := IsScalarTower.of_algebraMap_smul fun r x => by
    change ρ (algebraMap K E r) x = _
    rw [ρ.commutes]
    rfl
  let : Module.Finite K E := Module.Finite.of_basis t.basis
  let : Module.Finite E V := Module.Finite.of_restrictScalars_finite K E V
  have he : finrank E V = a := by
    have hh := finrank_mul_finrank K E V
    rw [t.finrank,hd] at hh
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero t.dim_ne_zero) hh
  let v := (Module.finBasisOfFinrankEq E V he).equivFun
  refine ⟨v.restrictScalars K,fun x => ?_⟩
  have hg : B x = t.gen • x := by
    change B x = ρ t.gen x
    rw [show ρ t.gen = B from t.lift_gen _ _]
  change v (B x) = t.gen • v x
  rw [hg,map_smul]

theorem layer_coordinates {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Module.End K V) (p : K[X])
    [Fact (Irreducible p)] (hm : p.Monic) (j : ℕ) :
    let L := columnLayer (aeval A p) j
    ∃ u : L ≃ₗ[K] (Fin (primaryColumn A p j) → AdjoinRoot p),
      ∀ x,u (A.restrict (columnLayer_invariant A p j) x) = AdjoinRoot.root p • u x := by
  refine power_coordinates (AdjoinRoot.powerBasis hm.ne_zero)
    (A.restrict (columnLayer_invariant A p j)) ?_ ?_
  · rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hm]
    exact columnLayer_annihilated A p j
  · exact (primaryColumn_rank A hm Fact.out j).symm

end Matrices.Prescribed
