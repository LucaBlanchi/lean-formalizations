module

public import AiMath.LittlewoodGcdImageDimension
public import OdlyzkoPoonen.Probability.UniformTransport

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- Translation of the domain pairs the fibers of any two points in the
image of a linear map. No independence of overlapping coordinate blocks
is inferred. -/
theorem uniformProbability_linear_fibers {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) {p q : W} (hp : p∈LinearMap.range f) (hq : q∈LinearMap.range f) :
    uniformProbability (fun v => f v=p)=uniformProbability (fun v => f v=q) := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hq
  have h := uniformProbability_equiv (Equiv.addRight (y-x)) (fun v => f v=q)
  have he : (fun v => f (Equiv.addRight (y-x) v)=q)=(fun v => f v=p) := by
    funext v
    apply propext
    change f (v+(y-x))=q ↔ f v=p
    rw [map_add,map_sub,hx,hy]
    constructor
    · intro hv
      apply add_right_cancel (b := q-p)
      calc
        f v+(q-p)=q := hv
        _=p+(q-p) := by abel
    · intro hv
      rw [hv]
      abel
  rwa [he] at h

/-- The probability law on two independent uniform bounded coefficient
vectors. The finite instances are transported from their coefficient bases. -/
noncomputable def gcdPresentationProbability {K : Type*} [Field K] [Fintype K]
    (a b p : K[X]) : ℝ := by
  letI : Fintype (degreeLT K a.natDegree) :=
    Fintype.ofEquiv (Fin a.natDegree → K) (degreeLTEquiv K a.natDegree).symm.toEquiv
  letI : Fintype (degreeLT K b.natDegree) :=
    Fintype.ofEquiv (Fin b.natDegree → K) (degreeLTEquiv K b.natDegree).symm.toEquiv
  exact uniformProbability (fun v => gcdPresentationMap a b v=p)

/-- Uniformity on the explicit gcd image. Over F₂ the formulas are exactly
those in the manuscript. A fixed affine translate preserves this statement. -/
theorem gcdPresentationProbability_uniform {K : Type*} [Field K] [Fintype K]
    (a b p q : K[X]) (ha : a≠0) (hb : b≠0)
    (hp : ∃ h : K[X],
      h.degree<((a.natDegree+b.natDegree-(EuclideanDomain.gcd a b).natDegree:ℕ):WithBot ℕ) ∧
        p=EuclideanDomain.gcd a b*h)
    (hq : ∃ h : K[X],
      h.degree<((a.natDegree+b.natDegree-(EuclideanDomain.gcd a b).natDegree:ℕ):WithBot ℕ) ∧
        q=EuclideanDomain.gcd a b*h) :
    gcdPresentationProbability a b p=gcdPresentationProbability a b q := by
  letI : Fintype (degreeLT K a.natDegree) :=
    Fintype.ofEquiv (Fin a.natDegree → K) (degreeLTEquiv K a.natDegree).symm.toEquiv
  letI : Fintype (degreeLT K b.natDegree) :=
    Fintype.ofEquiv (Fin b.natDegree → K) (degreeLTEquiv K b.natDegree).symm.toEquiv
  change uniformProbability (fun v => gcdPresentationMap a b v=p)=
    uniformProbability (fun v => gcdPresentationMap a b v=q)
  apply uniformProbability_linear_fibers
  · obtain ⟨α,β,hα,hβ,he⟩ := (bounded_gcd_image_range a b p ha hb).mpr hp
    exact ⟨(⟨α,mem_degreeLT.mpr (by simpa only [degree_eq_natDegree ha] using hα)⟩,⟨β,mem_degreeLT.mpr (by simpa only [degree_eq_natDegree hb] using hβ)⟩),he⟩
  · obtain ⟨α,β,hα,hβ,he⟩ := (bounded_gcd_image_range a b q ha hb).mpr hq
    exact ⟨(⟨α,mem_degreeLT.mpr (by simpa only [degree_eq_natDegree ha] using hα)⟩,⟨β,mem_degreeLT.mpr (by simpa only [degree_eq_natDegree hb] using hβ)⟩),he⟩

#print axioms gcdPresentationProbability_uniform
end AiMath.Littlewood
