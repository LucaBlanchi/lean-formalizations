module

public import Matrices.AdelicAdditiveFinite
public import Matrices.AdelicAdditiveInfinity

@[expose] public section

namespace Matrices
open IsDedekindDomain NumberField
noncomputable section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [NumberField K]
  [Algebra R K] [IsFractionRing R K] [IsIntegralClosure R ℤ K]

def additiveAdeleCell : Set (AdeleRing R K) :=
  {x | x.1 ∈ additiveInfinityCell K ∧ x.2 ∈ Set.range (additiveIntegralMap R K)}

omit [NumberField K] in
theorem additive_finite_integral_iff (x : K) :
    algebraMap K (FiniteAdeleRing R K) x ∈ Set.range (additiveIntegralMap R K) ↔
      ∃ a : 𝓞 K, (a : K) = x := by
  rw [additive_diagonal_integral]
  exact (IsIntegralClosure.isIntegral_iff (A:=R) (R:=ℤ)).symm.trans
    (IsIntegralClosure.isIntegral_iff (A:=𝓞 K) (R:=ℤ))

theorem additive_cell_unique (x : AdeleRing R K) :
    ∃! a : K, algebraMap K (AdeleRing R K) a + x ∈ additiveAdeleCell R K := by
  let f := algebraMap K (FiniteAdeleRing R K)
  let g := algebraMap K (InfiniteAdeleRing K)
  let S := (additiveIntegralMap R K).range
  obtain ⟨b,hb⟩ := additive_finite_approx x.2
  change x.2 - f b ∈ S at hb
  obtain ⟨a,ha,hu⟩ := additiveInfinityCell_exact K (x.1 - g b)
  refine ⟨(a:K)-b,?_,?_⟩
  · change g ((a:K)-b)+x.1 ∈ additiveInfinityCell K ∧ f ((a:K)-b)+x.2 ∈ S
    constructor
    · rw [map_sub,sub_add_eq_add_sub,add_sub_assoc]
      exact ha
    · rw [map_sub,sub_add_eq_add_sub,add_sub_assoc]
      exact S.add_mem ((additive_finite_integral_iff R K a).mpr ⟨a,rfl⟩) hb
  · intro c hc
    change g c+x.1 ∈ additiveInfinityCell K ∧ f c+x.2 ∈ S at hc
    have hh : f (c+b) ∈ S := by
      rw [map_add,show f c+f b = (f c+x.2)-(x.2-f b) by abel]
      exact S.sub_mem hc.2 hb
    obtain ⟨z,hz⟩ := (additive_finite_integral_iff R K _).mp hh
    have he : z = a := hu z (by
      change g (z:K)+(x.1-g b) ∈ additiveInfinityCell K
      rw [hz,map_add,show g c+g b+(x.1-g b) = g c+x.1 by abel]
      exact hc.1)
    rw [← he,hz,add_sub_cancel_right]

theorem additive_adele_exact : ExactCell (AdeleRing.principalSubgroup R K) (additiveAdeleCell R K) := by
  intro x
  obtain ⟨a,ha,hu⟩ := additive_cell_unique R K x
  refine ⟨⟨algebraMap K (AdeleRing R K) a,a,rfl⟩,ha,?_⟩
  rintro ⟨_,b,rfl⟩ hb
  exact Subtype.ext (congrArg (algebraMap K (AdeleRing R K)) (hu b hb))

end
end Matrices
