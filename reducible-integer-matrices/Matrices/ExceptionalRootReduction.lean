module

public import Matrices.ExceptionalPowerPrefix
public import Matrices.ExceptionalReductionRank

@[expose] public section

namespace Matrices

open NumberField Module Polynomial Finset

lemma exceptional_distinct_product {J R : Type*} [Fintype J] [CommRing R] [IsDomain R]
    (x : J → R) (hi : Function.Injective x) (P : R[X]) (hm : P.Monic)
    (hd : P.natDegree = Fintype.card J) (hr : ∀ i, P.IsRoot (x i)) :
    P = ∏ i, (X - C (x i)) := by
  classical
  have hh : univ.val.map x ≤ P.roots := by
    refine (Multiset.le_iff_subset (Multiset.Nodup.map hi univ.nodup)).mpr ?_
    intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact (mem_roots hm.ne_zero).mpr (hr i)
  have he := Multiset.eq_of_le_of_card_le hh (P.card_roots'.trans_eq (by simp [hd]))
  have hcard : P.roots.card = P.natDegree := by rw [← he]; simp [hd]
  have hx := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard
  rw [← he, Multiset.map_map] at hx
  exact hx.symm

variable {K L F J : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field F] [Fintype J] {p : ℕ}

theorem exceptional_root_reduction (σ : J → K →ₐ[ℚ] L) (hi : Function.Injective σ)
    (hc : Fintype.card J = finrank ℚ K) (r : 𝓞 L →+* F)
    [CharP F p] (hp : p.Prime) (hl : finrank ℚ K < p)
    (P : ℤ[X]) (hm : P.Monic) (hd : P.natDegree = finrank ℚ K)
    (a : 𝓞 K) (ha : aeval a P = 0)
    (hs : Function.Injective (fun j => σ j (a:K))) :
    ∃ x : J → F, P.map (Int.castRingHom F) = exceptionalRootProduct x ∧
      Nat.card (Set.range x) ≤ P.natDegree - (discr K).natAbs.factorization p := by
  classical
  let v (j : J) := RingOfIntegers.mapRingHom (σ j).toRingHom a
  have hv : Function.Injective v := fun i j he => hs (congrArg (fun z : 𝓞 L => (z:L)) he)
  have hr (j : J) : (P.map (algebraMap ℤ (𝓞 L))).IsRoot (v j) := by
    let ψ := RingOfIntegers.mapRingHom (σ j).toRingHom
    rw [IsRoot, eval_map_algebraMap]
    change aeval (ψ.toIntAlgHom a) P = 0
    rw [aeval_algHom_apply, ha, map_zero]
  have he := exceptional_distinct_product v hv _ (hm.map _) ((hm.natDegree_map _).trans
    (hd.trans hc.symm)) hr
  let ρ (j : J) := exceptionalReduction r (σ j)
  refine ⟨fun j => ρ j a, ?_, ?_⟩
  · have hh := congrArg (Polynomial.map r) he
    rw [Polynomial.map_map, Subsingleton.elim (r.comp (algebraMap ℤ (𝓞 L))) (Int.castRingHom F),
      Polynomial.map_prod] at hh
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hh
    exact hh
  · have hh : (discr K).natAbs.factorization p + Nat.card (Set.range ρ) = finrank ℚ K :=
      exceptional_reduction_card σ hi hc r hp hl
    have hu := Nat.card_image_le (f := fun z : 𝓞 K →+* F => z a) (Set.finite_range ρ)
    rw [← Set.range_comp] at hu
    exact hu.trans (by omega)

end Matrices
