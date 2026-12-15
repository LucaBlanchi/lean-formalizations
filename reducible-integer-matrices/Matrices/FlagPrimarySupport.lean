module

public import Matrices.KernelDim
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.EuclideanDomain.Field
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section


namespace Matrices
open Polynomial Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {r : ℕ}
    (A : Module.End K V) (f : Fin r → K[X])

theorem ker_prod_le_of_pairwise (s : Finset (Fin r))
    (hc : Pairwise fun i j => IsCoprime (f i) (f j))
    (P : Submodule K V) (hp : ∀ i, ker (aeval A (f i)) ≤ P) :
    ker (aeval A (∏ i ∈ s, f i)) ≤ P := by
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    simp [LinearMap.mem_ker, Module.End.one_apply] at hx
    rw [hx]; exact P.zero_mem
  | @insert i s hi ih =>
    have h : IsCoprime (f i) (∏ j ∈ s, f j) :=
      IsCoprime.prod_right fun j hj => hc (by rintro rfl; exact hi hj)
    rw [Finset.prod_insert hi,← sup_ker_aeval_eq_ker_aeval_mul_of_coprime A h]
    exact sup_le (hp i) ih

variable [FiniteDimensional K V]

theorem primary_meet_full (W : Submodule K V) (hW : ∀ x ∈ W, A x ∈ W)
    (g : K[X]) (hi : Irreducible g) (hd : finrank K (ker (aeval A g)) = g.natDegree)
    {x : V} (hx : x ∈ W) (hg : x ∈ ker (aeval A g)) (hn : x ≠ 0) :
    ker (aeval A g) ≤ W := by
  let P := W ⊓ ker (aeval A g)
  have hp : ∀ x ∈ P, A x ∈ P :=
    fun x h => ⟨hW x h.1, maps_ker_aeval A g x h.2⟩
  have hdvd : g ∣ (A.restrict hp).charpoly := by
    by_contra h
    have hc := hi.coprime_iff_not_dvd.mpr h
    have hdis := disjoint_ker_aeval_of_isCoprime (A.restrict hp) hc
    let y : P := ⟨x,hx,hg⟩
    have hy : y ∈ ker (aeval (A.restrict hp) g) := by
      apply mem_ker.mpr
      apply Subtype.ext
      rw [restrict_aeval_apply]
      exact mem_ker.mp hg
    have hz : y ∈ ker (aeval (A.restrict hp) (A.restrict hp).charpoly) := by
      rw [LinearMap.aeval_self_charpoly, LinearMap.ker_zero]
      exact Submodule.mem_top
    have he := (Submodule.disjoint_def.mp hdis) y hy hz
    exact hn (congrArg Subtype.val he)
  have hdim := natDegree_le_of_dvd hdvd (LinearMap.charpoly_monic _).ne_zero
  rw [LinearMap.charpoly_natDegree,← hd] at hdim
  have he : P = ker (aeval A g) := Submodule.eq_of_le_of_finrank_le inf_le_right hdim
  exact he.symm.le.trans inf_le_left

theorem primary_support_le (hc : Pairwise fun i j => IsCoprime (f i) (f j))
    (hi : ∀ i, Irreducible (f i)) (ha : A.charpoly = ∏ i, f i)
    (W P : Submodule K V) (hW : ∀ x ∈ W, A x ∈ W)
    (h : ∀ i, ker (aeval A (f i)) ≤ W → ker (aeval A (f i)) ≤ P) :
    W ≤ P := by
  have hd (i : Fin r) : finrank K (ker (aeval A (f i))) = (f i).natDegree := by
    refine primary_kernel_finrank (g := ∏ j ∈ Finset.univ.erase i, f j) ?_ ?_
    · exact IsCoprime.prod_right fun j hj => hc (Finset.mem_erase.mp hj).1.symm
    · rw [ha, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  have he : aeval (A.restrict hW) (∏ i, f i) = 0 := by
    ext x
    rw [restrict_aeval_apply,← ha, LinearMap.aeval_self_charpoly]
    rfl
  have hm : ker (aeval (A.restrict hW) (∏ i, f i)) ≤ P.comap W.subtype := by
    apply ker_prod_le_of_pairwise _ _ _ hc
    intro i y hy
    have hg : (y : V) ∈ ker (aeval A (f i)) := by
      rw [mem_ker, ← restrict_aeval_apply hW, mem_ker.mp hy]
      rfl
    change (y : V) ∈ P
    by_cases hn : (y : V) = 0
    · rw [hn]; exact P.zero_mem
    exact h i (primary_meet_full A W hW _ (hi i) (hd i) y.property hg hn) hg
  rw [he, LinearMap.ker_zero] at hm
  exact fun x hx => hm (show (⟨x,hx⟩ : W) ∈ (⊤ : Submodule K W) from Submodule.mem_top)

end Matrices
