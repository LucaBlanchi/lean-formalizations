module
public import Proofs.Deck

public import Proofs.Final
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Localization.BaseChange

/-! Cellular change of coefficients. The map on each cokernel is proved
to be a localization by clearing denominators first in degree two and
then in degree one. -/
@[expose] public noncomputable section
attribute [local instance] NonNormalTower.ringIdSurj

namespace NonNormalTower.Mapping

open Classical Module
open scoped nonZeroDivisors

variable {A : ℕ} {Y : Type} (R : Type) [CommRing R] (α : Motion (Bg A) Y)

def coB : ((Y → R) × (Y → R)) →ₗ[R] (Y → R) where
  toFun c y := c.1 (α (t A)⁻¹ y) + c.2 (α (x A*(t A)⁻¹) y)
    - c.2 (α (t A)⁻¹ y) - ∑ j ∈ Finset.range A, c.1 (α (x A^j) y)
  map_add' c d := by
    funext y
    simp only [Prod.fst_add,Prod.snd_add, Pi.add_apply,Finset.sum_add_distrib]
    ring
  map_smul' k c := by
    funext y
    simp only [Prod.smul_fst,Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul,Finset.mul_sum,mul_sub,mul_add]

abbrev cellCoeff := (Y → R) ⧸ LinearMap.range (coB R α)

def extend : (Y → ℤ) →ₗ[ℤ] (Y → R) where
  toFun f y := algebraMap ℤ R (f y)
  map_add' f g := by ext; simp
  map_smul' k f := by ext; simp

lemma coB_extend (f : (Y → ℤ) × (Y → ℤ)) :
    extend R (differential α f) = coB R α (extend R f.1,extend R f.2) := by
  ext; simp [extend,differential,coB]

def scalarMap : ((Y → ℤ) ⧸ (differential α).range) →ₗ[ℤ] cellCoeff R α :=
  (QuotientAddGroup.lift _ (((coB R α).range.mkQ.restrictScalars ℤ).comp
    (extend R)).toAddMonoidHom (by
      rintro _ ⟨f,rfl⟩
      change (coB R α).range.mkQ (extend R (differential α f)) = 0
      rw [coB_extend,←LinearMap.mem_ker,Submodule.ker_mkQ]
      exact ⟨_,rfl⟩)).toIntLinearMap

lemma scalarMap_mk (f : Y → ℤ) :
    scalarMap R α (QuotientAddGroup.mk f) = (coB R α).range.mkQ (extend R f) := rfl

variable (S : Submonoid ℤ) [IsLocalization S R]

omit [IsLocalization S R] in
lemma unit_end {B : Type} [AddCommGroup B] [Module R B] {s : ℤ}
    (hu : IsUnit (algebraMap ℤ R s)) :
    IsUnit (algebraMap ℤ (Module.End ℤ B) s) := by
  apply (Module.End.isUnit_iff _).mpr
  change Function.Bijective (fun x : B => s • x)
  simp_rw [←IsScalarTower.algebraMap_smul R s]
  obtain ⟨u,he⟩ := hu
  rw [←he]
  exact ⟨fun _ _ h => u.isUnit.smul_left_cancel.mp h,fun x =>
    ⟨(↑u⁻¹:R) • x,by dsimp only; rw [smul_smul,Units.mul_inv,one_smul]⟩⟩

lemma clear_row [Finite Y] (z : Y → R) :
    ∃ r : S, ∃ f : Y → ℤ, r.val • z = extend R f := by
  let := Fintype.ofFinite Y
  obtain ⟨r,h⟩ := IsLocalization.exist_integer_multiples S Finset.univ z
  choose f hf using fun i => h i (Finset.mem_univ _)
  exact ⟨r,f,funext fun i => (hf i).symm⟩

lemma clear_pair [Finite Y] (z : (Y → R) × (Y → R)) :
    ∃ r : S, ∃ f : (Y → ℤ) × (Y → ℤ),
      r.val • z = (extend R f.1,extend R f.2) := by
  obtain ⟨r,f,hf⟩ := clear_row R S z.1
  obtain ⟨s,g,hg⟩ := clear_row R S z.2
  refine ⟨r*s,(s.val • f,r.val • g),Prod.ext ?_ ?_⟩
  · change (r.val*s.val) • z.1 = extend R (s.val • f)
    rw [mul_comm,mul_smul,hf,map_smul]
  · change (r.val*s.val) • z.2 = extend R (r.val • g)
    rw [mul_smul,hg,map_smul]

lemma cell_local [Finite Y] (reg : S ≤ (ℤ)⁰) : IsLocalizedModule S (scalarMap R α) := by
  constructor
  · exact fun s => unit_end R (IsLocalization.map_units R s)
  · intro y
    obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨r,f,hf⟩ := clear_row R S z
    refine ⟨(QuotientAddGroup.mk f,r),?_⟩
    change r.val • (coB R α).range.mkQ z = (coB R α).range.mkQ (extend R f)
    rw [←map_zsmul,hf]
  · intro u v he
    obtain ⟨z,hz⟩ := QuotientAddGroup.mk'_surjective (differential α).range (u-v)
    have h : (coB R α).range.mkQ (extend R z) = 0 := by
      change scalarMap R α (QuotientAddGroup.mk' _ z) = 0
      rw [hz,map_sub,he,sub_self]
    rw [←LinearMap.mem_ker,Submodule.ker_mkQ] at h
    obtain ⟨y,hy⟩ := h
    obtain ⟨r,f,hf⟩ := clear_pair R S y
    have e : differential α f = r.val • z := by
      suffices extend R (differential α f) = extend R (r.val • z) from
        funext fun i => IsLocalization.injective R reg (congrFun this i)
      rw [coB_extend,←hf,map_zsmul,hy,map_zsmul]
    refine ⟨r,?_⟩
    change r.val • u = r.val • v
    rw [←sub_eq_zero,←zsmul_sub,←hz]
    change r.val • QuotientAddGroup.mk' _ z = 0
    rw [←map_zsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨f,e⟩

end NonNormalTower.Mapping
