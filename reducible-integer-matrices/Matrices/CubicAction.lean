module

public import Matrices.QuarticRoots
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

namespace Matrices
open Polynomial Module
noncomputable section

variable {n : ℕ} {f : ℤ[X]}

theorem exceptional_labels (hm : f.Monic) (hd : f.natDegree = n)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) :
    let K := Quartic.RootField f
    ∃ (a : Fin n → K) (φ : Gal(K/ℚ) →* Equiv.Perm (Fin n)),
      Function.Injective a ∧ (∀ i, aeval (a i) (f.map (Int.castRingHom ℚ)) = 0) ∧
      Function.Injective φ ∧ (∀ g i, g (a i) = a (φ g i)) ∧ n ∣ finrank ℚ K := by
  classical
  let K := Quartic.RootField f
  let p := f.map (Int.castRingHom ℚ)
  have he : (∏ _i : Fin 1, f).map (algebraMap ℤ ℚ) = p := by simp [p]
  have hs : (p.map (algebraMap ℚ K)).Splits := by
    rw [← he]; exact Polynomial.SplittingField.splits _
  have hn : p.natDegree = n := (hm.natDegree_map _).trans hd
  have hh : Fintype.card (p.rootSet K) = n :=
    (Polynomial.card_rootSet_eq_natDegree hi.separable hs).trans hn
  let e := (Fintype.equivFinOfCardEq hh).symm
  let a : Fin n → K := fun i => (e i).val
  have ha : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  have har (i) : aeval (a i) p = 0 := (mem_rootSet.mp (e i).property).2
  have hall (x : K) (hx : aeval x p = 0) : ∃ i, a i = x :=
    (distinct_roots_bound p (hm.map _) a ha har).2 hn x hx
  have hσ (σ : Gal(K/ℚ)) : ∃ u : Equiv.Perm (Fin n), ∀ j, σ (a j) = a (u j) := by
    choose u hu using fun j => hall (σ (a j)) (by rw [aeval_algHom_apply,har,map_zero])
    have hni : Function.Injective u := by
      intro j l h
      exact ha (σ.injective ((hu j).symm.trans ((congrArg a h).trans (hu l))))
    exact ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp hni),fun j => (hu j).symm⟩
  choose u hu using hσ
  let φ : Gal(K/ℚ) →* Equiv.Perm (Fin n) :=
    { toFun := u
      map_one' := by
        ext j : 1
        exact ha (hu 1 j).symm
      map_mul' := by
        intro σ τ
        ext j : 1
        apply ha
        exact (hu (σ*τ) j).symm.trans ((congrArg σ (hu τ j)).trans (hu σ _)) }
  refine ⟨a,φ,ha,har,?_,hu,hn ▸ hi.natDegree_dvd_finrank hs⟩
  intro σ τ hστ
  refine AlgEquiv.ext fun x => (AlgHom.mem_equalizer σ.toAlgHom τ.toAlgHom x).mp
    ((SetLike.ext_iff.mp ?_ x).mpr Algebra.mem_top)
  rw [eq_top_iff, ← SplittingField.adjoin_rootSet ((∏ _i : Fin 1, f).map (algebraMap ℤ ℚ)),
    Algebra.adjoin_le_iff]
  intro y hy
  have hz : aeval y p = 0 := by rw [← he];exact (mem_rootSet.mp hy).2
  obtain ⟨j,rfl⟩ := hall y hz
  change σ (a j) = τ (a j)
  rw [hu,hu,show u σ = u τ from hστ]

theorem exceptional_not_surjective {a : Fin n → Quartic.RootField f}
    (ha : Function.Injective a) (hr : ∀ i, aeval (a i) (f.map (Int.castRingHom ℚ)) = 0)
    {φ : Gal(Quartic.RootField f/ℚ) →* Equiv.Perm (Fin n)}
    (ht : ∀ g i, g (a i) = a (φ g i)) (hp : ¬FullSymmetric n (f.map (Int.castRingHom ℚ))) :
    ¬Function.Surjective φ := by
  intro h
  apply hp
  refine ⟨fun _ => f,fun _ => rfl,fun _ => a,⟨?_,?_⟩,?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ h'
    have h₀ : i = k := Subsingleton.elim _ _
    subst k
    exact congrArg (Sigma.mk i) (ha h')
  · intro _ j
    rw [aeval_eq_aeval_map (φ := Int.castRingHom ℚ) (by exact Subsingleton.elim _ _)]
    exact hr j
  · apply top_unique
    intro σ _
    obtain ⟨g,hg⟩ := h (σ 0)
    exact ⟨g,fun i j => by rw [ht,hg,show i = 0 from Subsingleton.elim _ _]⟩

end
end Matrices
