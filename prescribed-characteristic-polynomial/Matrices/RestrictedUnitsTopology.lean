module

public import Matrices.OpenUnitMap
public import Matrices.OpenHomChart
public import Matrices.SubmonoidUnitsTopology
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Topology.Algebra.RestrictedProduct.Units

@[expose] public section

namespace Matrices
open Filter Topology
noncomputable section

variable {ι : Type*} (R : ι → Type*) [∀ i, Monoid (R i)]

def restrictedStructureHom {S : ι → Type*} [∀ i, SetLike (S i) (R i)]
    [∀ i, SubmonoidClass (S i) (R i)] (B : ∀ i, S i) :
    (∀ i, B i) →* RestrictedProduct R (fun i => (B i : Set (R i))) cofinite where
  toFun := RestrictedProduct.structureMap R (fun i => (B i : Set (R i))) cofinite
  map_one' := by ext i; rfl
  map_mul' _ _ := by ext i; rfl

variable [∀ i, TopologicalSpace (R i)] (B : ∀ i, Submonoid (R i))

def unitsIntegralChart : ((∀ i, B i))ˣ ≃ₜ* (∀ i, (B i).units) where
  toMulEquiv := (MulEquiv.piUnits).trans
    (MulEquiv.piCongrRight fun i => (B i).unitsEquivUnitsType.symm)
  continuous_toFun := continuous_pi fun i =>
    (submonoidUnitsHomeomorph (B i)).symm.continuous.comp
      ((continuous_apply i).comp ContinuousMulEquiv.piUnits.continuous)
  continuous_invFun := ContinuousMulEquiv.piUnits.symm.continuous.comp
    (continuous_pi fun i => (submonoidUnitsHomeomorph (B i)).continuous.comp (continuous_apply i))

instance units_integral_open [hb : Fact (∀ i, IsOpen (B i : Set (R i)))] :
    Fact (∀ i, IsOpen ((B i).units : Set (R i)ˣ)) :=
  ⟨fun i => Submonoid.isOpen_units (hb.out i)⟩

instance units_ofClass_integral_open [hb : Fact (∀ i, IsOpen (B i : Set (R i)))] :
    Fact (∀ i, IsOpen ((Submonoid.ofClass (B i)).units : Set (R i)ˣ)) :=
  ⟨fun i => Submonoid.isOpen_units (show IsOpen ((Submonoid.ofClass (B i) : Submonoid (R i)) : Set (R i)) from hb.out i)⟩

variable [∀ i, ContinuousMul (R i)] [hB : Fact (∀ i, IsOpen (B i : Set (R i)))]

theorem restrictedUnits_continuous :
    Continuous (RestrictedProduct.unitsEquiv R (B := B) (𝓕 := cofinite)) := by
  let s := Units.map (restrictedStructureHom R B)
  have hs : IsOpenEmbedding s := openEmbedding_units_map
    (RestrictedProduct.isOpenEmbedding_structureMap hB.out)
  apply hom_continuous_open_chart
    (RestrictedProduct.unitsEquiv R (B := B) (𝓕 := cofinite)).toMonoidHom s hs 1 (map_one s)
  let t := restrictedStructureHom (fun i => (R i)ˣ) (fun i => (B i).units)
  have ht : Continuous t := (RestrictedProduct.isOpenEmbedding_structureMap
    (fun i => Submonoid.isOpen_units (hB.out i))).continuous
  exact ht.comp (unitsIntegralChart R B).continuous

 theorem restrictedUnits_symm_continuous :
    Continuous (RestrictedProduct.unitsEquiv R (B := B) (𝓕 := cofinite)).symm := by
  have hG : IsTopologicalGroup (RestrictedProduct (fun i => (R i)ˣ)
      (fun i => ((Submonoid.ofClass (B i)).units : Set (R i)ˣ)) cofinite) := by
    apply RestrictedProduct.isTopologicalGroup
  let s := Units.map (restrictedStructureHom R B)
  have hs : Continuous s := ((RestrictedProduct.isOpenEmbedding_structureMap hB.out).continuous).units_map _
  let t := restrictedStructureHom (fun i => (R i)ˣ) (fun i => (B i).units)
  have ht : IsOpenEmbedding t := RestrictedProduct.isOpenEmbedding_structureMap
    (fun i => Submonoid.isOpen_units (hB.out i))
  apply @hom_continuous_open_chart _ _ _ _ _ hG _ _ _ _
    (RestrictedProduct.unitsEquiv R (B := B) (𝓕 := cofinite)).symm.toMonoidHom t ht 1 (map_one t)
  exact hs.comp (unitsIntegralChart R B).symm.continuous

end
end Matrices

namespace Matrices
open Filter
noncomputable section

variable {ι : Type*} (R : ι → Type*) [∀ i, Monoid (R i)]
    [∀ i, TopologicalSpace (R i)] [∀ i, ContinuousMul (R i)]
    (B : ∀ i, Submonoid (R i)) [Fact (∀ i, IsOpen (B i : Set (R i)))]

def restrictedUnitsContinuousEquiv :
    (RestrictedProduct R (fun i => (B i : Set (R i))) cofinite)ˣ ≃ₜ*
      RestrictedProduct (fun i => (R i)ˣ)
        (fun i => ((Submonoid.ofClass (B i)).units : Set (R i)ˣ)) cofinite where
  toMulEquiv := RestrictedProduct.unitsEquiv R
  continuous_toFun := restrictedUnits_continuous R B
  continuous_invFun := restrictedUnits_symm_continuous R B

end
end Matrices
