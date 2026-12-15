module

public import Matrices.JointIrreducible

@[expose] public section


open Polynomial NumberField
namespace Matrices

variable {r : ℕ} {m : Fin r → ℕ} {f : Fin r → ℚ[X]}

/-- The product group acts faithfully on the splitting field. In the other
direction every automorphism permutes the roots inside each block. -/
theorem RationalFullGalois.mulEquiv (h : RationalFullGalois m f)
    (hf : ∀ i, (f i).Monic ∧ (f i).natDegree = m i) :
    let K := (∏ i, f i).SplittingField
    ∃ (a : ∀ i, Fin (m i) → K)
      (e : Gal(K/ℚ) ≃* (∀ i, Equiv.Perm (Fin (m i)))),
      Function.Injective (fun x : Σ i, Fin (m i) => a x.1 x.2) ∧
      (∀ i j, aeval (a i j) (f i) = 0) ∧
      ∀ (σ : Gal(K/ℚ)) i j, σ (a i j) = a i (e σ i j) := by
  classical
  obtain ⟨g,he,a,ha,ht⟩ := h
  have he' : (∏ i, f i) = (∏ i, g i).map (algebraMap ℤ ℚ) := by
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => (he i).symm
  dsimp only
  rw [he']
  let K := jointField g
  have hi (i) : Function.Injective (a i) := fun j l hh => by
    simpa using ha.1 (a₁ := ⟨i,j⟩) (a₂ := ⟨i,l⟩) hh
  have hr (i j) : aeval (a i j) (f i) = 0 := by
    rw [← he i, ← aeval_eq_aeval_map (by exact Subsingleton.elim _ _)]
    exact ha.2 i j
  have hall (i) (x : K) (hx : aeval x (f i) = 0) : ∃ j, a i j = x :=
    (distinct_roots_bound (f i) (hf i).1 (a i) (hi i) (hr i)).2 (hf i).2 x hx
  have hσ (σ : Gal(K/ℚ)) (i) : ∃ u : Equiv.Perm (Fin (m i)),
      ∀ j, σ (a i j) = a i (u j) := by
    choose u hu using fun j => hall i (σ (a i j)) (by
      rw [aeval_algHom_apply,hr,map_zero])
    have hni : Function.Injective u := by
      intro j l h
      exact hi i (σ.injective ((hu j).symm.trans ((congrArg (a i) h).trans (hu l))))
    exact ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp hni),fun j => (hu j).symm⟩
  choose u hu using hσ
  let e : Gal(K/ℚ) →* (∀ i, Equiv.Perm (Fin (m i))) :=
    { toFun := u
      map_one' := by
        ext i j : 2
        exact hi i (hu 1 i j).symm
      map_mul' := by
        intro σ τ
        ext i j : 2
        apply hi i
        exact (hu (σ*τ) i j).symm.trans ((congrArg σ (hu τ i j)).trans (hu σ i _)) }
  have hinj : Function.Injective e := by
    intro σ τ hστ
    refine AlgEquiv.ext fun x => (AlgHom.mem_equalizer σ.toAlgHom τ.toAlgHom x).mp
      ((SetLike.ext_iff.mp ?_ x).mpr Algebra.mem_top)
    rw [eq_top_iff, ← SplittingField.adjoin_rootSet ((∏ i, g i).map (algebraMap ℤ ℚ)),
      Algebra.adjoin_le_iff]
    intro y hy
    have hz : aeval y (∏ i, f i) = 0 := by
      rw [he']
      exact (mem_rootSet.mp hy).2
    rw [map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i,_,hyi⟩ := hz
    obtain ⟨j,rfl⟩ := hall i y hyi
    change σ (a i j) = τ (a i j)
    rw [hu,hu,show u σ = u τ from hστ]
  have hsurj : Function.Surjective e := by
    intro π
    have hπ : π ∈ rootAction a := ht.symm ▸ Subgroup.mem_top π
    obtain ⟨σ,hσ'⟩ := hπ
    refine ⟨σ,?_⟩
    ext i j : 2
    exact hi i ((hu σ i j).symm.trans (hσ' i j))
  exact ⟨a,MulEquiv.ofBijective e ⟨hinj,hsurj⟩,ha.1,hr,hu⟩

end Matrices

