module

public import AiMath.LittlewoodGcdImageRange
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- The actual linear map on the two bounded coefficient spaces. -/
noncomputable def gcdPresentationMap {K : Type*} [Field K] (a b : K[X]) :
    (degreeLT K a.natDegree × degreeLT K b.natDegree) →ₗ[K] K[X] where
  toFun v := b*(v.1:K[X])+a*(v.2:K[X])
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,mul_add]; ring
  map_smul' c v := by simp [mul_smul_comm,smul_add]

noncomputable def boundedMultipleMap {K : Type*} [Field K] (g : K[X]) (m : ℕ) :
    degreeLT K m →ₗ[K] K[X] where
  toFun h := g*(h:K[X])
  map_add' h j := by simp [mul_add]
  map_smul' c h := by simp [mul_smul_comm]

theorem degreeLT_finrank {K : Type*} [Field K] (m : ℕ) :
    Module.finrank K (degreeLT K m)=m := by
  simpa using Module.finrank_eq_card_basis (degreeLT.basis K m)

/-- Dimension of the image in §2.3. -/
theorem gcdPresentationMap_finrank_range {K : Type*} [Field K] (a b : K[X])
    (ha : a≠0) (hb : b≠0) :
    Module.finrank K (LinearMap.range (gcdPresentationMap a b))=
      a.natDegree+b.natDegree-(EuclideanDomain.gcd a b).natDegree := by
  let g := EuclideanDomain.gcd a b
  let m := a.natDegree+b.natDegree-g.natDegree
  have hg : g≠0 := by intro h; exact ha (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  have hrange : LinearMap.range (gcdPresentationMap a b)=
      LinearMap.range (boundedMultipleMap g m) := by
    ext p
    constructor
    · rintro ⟨⟨α,β⟩,hp⟩
      obtain ⟨h,hh,he⟩ := (bounded_gcd_image_range a b p ha hb).mp
        ⟨α,β,by simpa only [degree_eq_natDegree ha] using mem_degreeLT.mp α.property,
          by simpa only [degree_eq_natDegree hb] using mem_degreeLT.mp β.property,hp⟩
      exact ⟨⟨h,mem_degreeLT.mpr hh⟩,he.symm⟩
    · rintro ⟨h,hp⟩
      obtain ⟨α,β,hα,hβ,he⟩ := (bounded_gcd_image_range a b p ha hb).mpr
        ⟨h,mem_degreeLT.mp h.property,hp.symm⟩
      exact ⟨(⟨α,mem_degreeLT.mpr (by simpa only [degree_eq_natDegree ha] using hα)⟩,⟨β,mem_degreeLT.mpr (by simpa only [degree_eq_natDegree hb] using hβ)⟩),he⟩
  have hinj : Function.Injective (boundedMultipleMap g m) := by
    intro h j he
    apply Subtype.ext
    exact mul_left_cancel₀ hg he
  rw [hrange,← (LinearEquiv.ofInjective (boundedMultipleMap g m) hinj).finrank_eq]
  exact degreeLT_finrank m

/-- Rank-nullity gives the claimed kernel dimension t=degree(gcd(a,b)). -/
theorem gcdPresentationMap_finrank_ker {K : Type*} [Field K] (a b : K[X])
    (ha : a≠0) (hb : b≠0) :
    Module.finrank K (LinearMap.ker (gcdPresentationMap a b))=
      (EuclideanDomain.gcd a b).natDegree := by
  have h := (gcdPresentationMap a b).finrank_range_add_finrank_ker
  rw [gcdPresentationMap_finrank_range a b ha hb,Module.finrank_prod,
    degreeLT_finrank,degreeLT_finrank] at h
  have hga := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left a b) ha
  omega

#print axioms gcdPresentationMap_finrank_ker
end AiMath.Littlewood
