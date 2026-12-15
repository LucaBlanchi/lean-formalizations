module

public import Matrices.ExceptionalInertia
public import Matrices.ExceptionalSwap
public import Matrices.IntegralFrobenius

@[expose] public section

namespace Matrices

open scoped Classical
open NumberField Module MulAction

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

/-- Galois action on the embeddings of a number field in a normal overfield. -/
noncomputable def exceptionalAction : Gal(L/ℚ) →* Equiv.Perm (K →ₐ[ℚ] L) where
  toFun g :=
    { toFun := fun σ => g.toAlgHom.comp σ
      invFun := fun σ => g.symm.toAlgHom.comp σ
      left_inv := fun σ => by ext; simp
      right_inv := fun σ => by ext; simp }
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl

variable {K L} [IsGalois ℚ L] [Algebra K L] {p : ℕ}

theorem exceptional_tame_swap
    (hc : Fintype.card (K →ₐ[ℚ] L) = finrank ℚ K)
    (hi : Function.Injective (exceptionalAction K L))
    (hp : p.Prime) (hl : finrank ℚ K < p)
    (hd : (discr K).natAbs.factorization p = 1) :
    ∃ g : Gal(L/ℚ), (exceptionalAction K L g).IsSwap := by
  classical
  let inst : Fact p.Prime := ⟨hp⟩
  have hk : p ∣ (discr K).natAbs := (hp.dvd_iff_one_le_factorization
    (Int.natAbs_ne_zero.mpr (discr_ne_zero K))).mpr hd.ge
  have hl' : (p:ℤ) ∣ discr L := dvd_trans
    (show (p:ℤ) ∣ discr K from Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hk))
    (NumberField.discr_dvd_discr K L)
  obtain ⟨r,_,_⟩ := exists_integral_frobenius L p
  obtain ⟨g,hg,hg'⟩ := exceptional_inertia_element r hl'
  have hr := exceptional_reduction_card id Function.injective_id hc r hp hl
  rw [hd, ← hc] at hr
  refine ⟨g, exceptional_one_collision (fun σ : K →ₐ[ℚ] L => exceptionalReduction r σ)
    hr _ (fun h => hg (hi (h.trans (map_one _).symm))) ?_⟩
  intro σ
  exact RingHom.ext fun x => hg' (RingOfIntegers.mapRingHom σ.toRingHom x)

theorem exceptional_tame_bounds
    (hc : Fintype.card (K →ₐ[ℚ] L) = finrank ℚ K)
    (hi : Function.Injective (exceptionalAction K L))
    (hprim : IsPreprimitive (exceptionalAction K L).range (K →ₐ[ℚ] L))
    (hproper : (exceptionalAction K L).range ≠ ⊤)
    (hp : p.Prime) (hl : finrank ℚ K < p) (hd : p ∣ (discr K).natAbs) :
    2 ≤ (discr K).natAbs.factorization p ∧ (discr K).natAbs.factorization p < finrank ℚ K := by
  classical
  have hk := (hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr (discr_ne_zero K))).mp hd
  constructor
  · by_contra! h
    obtain ⟨g,hg⟩ := exceptional_tame_swap hc hi hp hl (by omega)
    exact hproper (Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem
      hprim _ hg ⟨g,rfl⟩)
  · let inst : Fact p.Prime := ⟨hp⟩
    obtain ⟨r,_,_⟩ := exists_integral_frobenius L p
    have hr := exceptional_reduction_card id Function.injective_id hc r hp hl
    have hh : Nonempty (K →ₐ[ℚ] L) := Fintype.card_pos_iff.mp (hc.symm ▸ Module.finrank_pos)
    have hpos : 0 < Nat.card (Set.range (fun j : K →ₐ[ℚ] L => exceptionalReduction r (id j))) :=
      Nat.card_pos
    omega

end Matrices
