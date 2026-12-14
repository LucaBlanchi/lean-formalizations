module

public import AiMath.LittlewoodGcdImageUniform
public import AiMath.LittlewoodProductPrefix
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- The first m coefficients of a product determine its degree-<m
multiplier when the constant coefficient is a unit. -/
theorem bounded_multiple_prefix_injective {K : Type*} [Field K] (g : K[X]) (m : ℕ)
    (hg : IsUnit (g.coeff 0)) : Function.Injective
      (fun h : degreeLT K m => fun i : Fin m => (g*(h:K[X])).coeff i.val) := by
  intro h j he
  apply Subtype.ext
  ext k
  by_cases hk : k<m
  · apply product_prefix_cancel g (h:K[X]) (j:K[X]) hg k _ k le_rfl
    intro r hr
    exact congrFun he ⟨r,by omega⟩
  · have hh := mem_degreeLT.mp h.property
    have hj := mem_degreeLT.mp j.property
    have hmk : (m:WithBot ℕ)≤k := by exact_mod_cast (show m≤k by omega)
    rw [coeff_eq_zero_of_degree_lt (hh.trans_le hmk),coeff_eq_zero_of_degree_lt (hj.trans_le hmk)]

/-- The last m coefficients in degrees degree(g),...,degree(g)+m-1
determine the multiplier. This follows from the highest nonzero coefficient
of a difference, and does not assume that g is squarefree. -/
theorem bounded_multiple_suffix_injective {K : Type*} [Field K] (g : K[X]) (m : ℕ)
    (hg : g≠0) : Function.Injective
      (fun h : degreeLT K m => fun i : Fin m => (g*(h:K[X])).coeff (g.natDegree+i.val)) := by
  intro h j he
  apply Subtype.ext
  by_contra hne
  have hq : (h:K[X])-(j:K[X])≠0 := sub_ne_zero.mpr hne
  have hdeg : ((h:K[X])-(j:K[X])).degree<(m:WithBot ℕ) :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt (mem_degreeLT.mp h.property) (mem_degreeLT.mp j.property))
  rw [degree_eq_natDegree hq] at hdeg
  have hN : ((h:K[X])-(j:K[X])).natDegree<m := by exact_mod_cast hdeg
  have hz : (g*((h:K[X])-(j:K[X]))).coeff
      (g.natDegree+((h:K[X])-(j:K[X])).natDegree)=0 := by
    rw [mul_sub,coeff_sub]
    exact sub_eq_zero.mpr (congrFun he ⟨_,hN⟩)
  rw [← natDegree_mul hg hq,coeff_natDegree] at hz
  exact (leadingCoeff_ne_zero.mpr (mul_ne_zero hg hq)) hz

/-- Finite coefficient coordinates make each injective projection a
bijection. The projections need not be independent of one another. -/
theorem bounded_multiple_projection_bijective {K : Type*} [Field K] [Fintype K]
    (g : K[X]) (m : ℕ) (hg0 : IsUnit (g.coeff 0)) (hg : g≠0) :
    Function.Bijective (fun h : degreeLT K m => fun i : Fin m => (g*(h:K[X])).coeff i.val) ∧
    Function.Bijective (fun h : degreeLT K m => fun i : Fin m =>
      (g*(h:K[X])).coeff (g.natDegree+i.val)) := by
  letI : Fintype (degreeLT K m) := Fintype.ofEquiv (Fin m → K) (degreeLTEquiv K m).symm.toEquiv
  have hcard : Fintype.card (degreeLT K m)=Fintype.card (Fin m → K) :=
    Fintype.card_congr (degreeLTEquiv K m).toEquiv
  exact ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨bounded_multiple_prefix_injective g m hg0,hcard⟩,
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨bounded_multiple_suffix_injective g m hg,hcard⟩⟩

#print axioms bounded_multiple_projection_bijective
end AiMath.Littlewood
