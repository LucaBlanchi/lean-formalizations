module

public import Matrices.PrescribedModel
public import Matrices.RationalFactorIntegral
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

namespace Matrices.Prescribed

open Finset Polynomial UniqueFactorizationMonoid

theorem factors_exist {n : ℕ} (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree = n) :
    ∃ r : ℕ, ∃ F : Factors n r,F.poly = f.map (Int.castRingHom ℚ) := by
  classical
  let g := f.map (Int.castRingHom ℚ)
  have hg : g.Monic := hf.map _
  let s := normalizedFactors g
  let r := s.toFinset.card
  let e : Fin r ≃ s.toFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let p (i : Fin r) : ℚ[X] := (e i).val
  let m (i : Fin r) := s.count (p i)
  have hs (i) : p i ∈ normalizedFactors g := Multiset.mem_toFinset.mp (e i).property
  have hi (i) := irreducible_of_normalized_factor _ (hs i)
  have hm (i) : (p i).Monic := (normalize_normalized_factor _ (hs i)) ▸
    monic_normalize (hi i).ne_zero
  have he : ∏ i,p i^m i = g := by
    change ∏ i,(e i).val^s.count (e i).val = g
    rw [e.prod_comp (fun i : s.toFinset => i.val^s.count i.val)]
    rw [prod_coe_sort s.toFinset (fun i => i^s.count i),← prod_multiset_count]
    exact (prod_normalizedFactors_eq hg.ne_zero).trans hg.normalize_eq_self
  refine ⟨r,⟨p,m,hm,?_,hi,?_,?_,?_⟩,he⟩
  · intro i
    obtain ⟨q,hq,_,h,_⟩ := rational_factor_integral hf (hm i) (dvd_of_mem_normalizedFactors (hs i))
    exact ⟨q,hq,h⟩
  · intro i j hij
    apply ((hi i).isCoprime_or_dvd _).resolve_right
    intro ht
    apply hij
    apply e.injective
    apply Subtype.ext
    have hu := normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr ((hi i).associated_of_dvd (hi j) ht))
    rwa [(hm i).normalize_eq_self,(hm j).normalize_eq_self] at hu
  · exact fun i => Multiset.count_pos.mpr (hs i)
  · have hh := congrArg natDegree he
    rw [natDegree_prod_of_monic _ _ (fun i _ => (hm i).pow _)] at hh
    simp only [natDegree_pow] at hh
    rw [← hd,← hf.natDegree_map (Int.castRingHom ℚ)]
    simpa only [mul_comm] using hh

end Matrices.Prescribed
