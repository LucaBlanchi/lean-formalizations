module

public import Matrices.ExceptionalMinimum
public import Matrices.ExceptionalCentered

@[expose] public section

namespace Matrices
open NumberField Module Polynomial MulAction
open scoped Pointwise

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

theorem exceptional_embedding_sep [IsGalois ℚ L]
    (hp : IsPreprimitive (exceptionalAction K L).range (K →ₐ[ℚ] L))
    {x : K} (hn : x ≠ 0) (ht : Algebra.trace ℚ K x = 0) :
    Function.Injective (fun σ : K →ₐ[ℚ] L => σ x) := by
  intro σ τ he
  let B := {ρ : K →ₐ[ℚ] L | ρ x = σ x}
  have hb : IsBlock (exceptionalAction K L).range B := by
    apply isBlock_iff_smul_eq_of_mem.mpr
    rintro ⟨_,g,rfl⟩ ρ (hr : ρ x = σ x) (hg : g (ρ x) = σ x)
    rw [hr] at hg
    ext υ
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change g.symm (υ x) = σ x ↔ υ x = σ x
    rw [AlgEquiv.symm_apply_eq,hg]
  rcases hp.isTrivialBlock_of_isBlock hb with h|h
  · exact h (show σ ∈ B from rfl) (show τ ∈ B from he.symm)
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (σ x)).mpr
    (fun g => show g.toAlgHom.comp σ ∈ B from h.symm ▸ Set.mem_univ _)
  have heq : x = algebraMap ℚ K a := σ.injective (ha.symm.trans (σ.commutes a).symm)
  rw [heq, Algebra.trace_algebraMap, nsmul_eq_mul] at ht
  have ha0 := (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr finrank_pos.ne')
  exact (hn (by rw [heq,ha0,map_zero])).elim

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

theorem exceptional_generator_equiv {x : K} (h : ExceptionalShortest x)
    (hc : Fintype.card (K →ₐ[ℚ] L) = finrank ℚ K)
    [IsGalois ℚ L] (hp : IsPreprimitive (exceptionalAction K L).range (K →ₐ[ℚ] L)) :
    ∃ _h : Fact (Irreducible (minpoly ℚ x)), Nonempty (AdjoinRoot (minpoly ℚ x) ≃ₐ[ℚ] K) := by
  classical
  let p := minpoly ℚ x
  have hx := Algebra.IsIntegral.isIntegral (R := ℚ) x
  let hfact : Fact (Irreducible p) := ⟨minpoly.irreducible hx⟩
  let i := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ K) x (minpoly.aeval ℚ x)
  have hi : Function.Injective (fun σ : K →ₐ[ℚ] L => σ.comp i) := by
    intro σ τ he
    apply exceptional_embedding_sep hp h.nonzero h.centered
    have hii : i (AdjoinRoot.root p) = x := AdjoinRoot.liftAlgHom_root _ _ _ _
    simpa only [AlgHom.comp_apply,hii] using DFunLike.congr_fun he (AdjoinRoot.root p)
  have hu : finrank ℚ K ≤ p.natDegree := by
    rw [← hc]
    let j (σ : K →ₐ[ℚ] L) : p.rootSet L := ⟨σ x,by
      rw [mem_rootSet]
      exact ⟨hfact.out.ne_zero,by rw [aeval_algHom_apply];simp [p]⟩⟩
    have hu := Fintype.card_le_of_injective j (fun _ _ he =>
      exceptional_embedding_sep hp h.nonzero h.centered (congrArg Subtype.val he))
    exact hu.trans (by simpa [Set.ncard, Nat.card_eq_fintype_card] using (ncard_rootSet_le p L))
  have he : finrank ℚ (AdjoinRoot p) = finrank ℚ K :=
    (exceptional_root_degree p).trans (le_antisymm (minpoly.natDegree_le x) hu)
  exact ⟨hfact,⟨AlgEquiv.ofBijective i ⟨i.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := i.toLinearMap) he).mp
      i.injective⟩⟩⟩

end Matrices

namespace Matrices
open NumberField Module Polynomial MulAction

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

variable {f g : ℚ[X]} [hf : Fact (Irreducible f)] [hg : Fact (Irreducible g)]

theorem exceptional_split_map (hm : f.Monic) (e : AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot g) :
    Nonempty (f.SplittingField →ₐ[ℚ] g.SplittingField) := by
  have hn : Nonempty (AdjoinRoot g →ₐ[ℚ] g.SplittingField) :=
    Fintype.card_pos_iff.mp (by rw [exceptional_embedding_card]; exact finrank_pos)
  let i := (Classical.choice hn).comp e.toAlgHom
  have hv := Normal.splits (inferInstance : Normal ℚ g.SplittingField) (i (AdjoinRoot.root f))
  erw [minpoly.algHom_eq i i.injective,AdjoinRoot.minpoly_root hf.out.ne_zero,hm.leadingCoeff,
    inv_one,map_one,mul_one] at hv
  exact ⟨IsSplittingField.lift f.SplittingField f hv⟩

theorem exceptional_split_equiv (hm : f.Monic) (hm' : g.Monic)
    (e : AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot g) :
    Nonempty (f.SplittingField ≃ₐ[ℚ] g.SplittingField) := by
  obtain ⟨i⟩ := exceptional_split_map hm e
  obtain ⟨j⟩ := exceptional_split_map hm' e.symm
  exact ⟨AlgEquiv.ofBijective i ⟨i.injective,fun y => by
    obtain ⟨x,hx⟩ := (i.comp j).bijective.2 y
    exact ⟨j x,hx⟩⟩⟩

variable {K L K' L' : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field K'] [NumberField K'] [Field L'] [NumberField L']

noncomputable def exceptionalEmbEquiv (e : K ≃ₐ[ℚ] K') (a : L ≃ₐ[ℚ] L') :
    (K →ₐ[ℚ] L) ≃ (K' →ₐ[ℚ] L') where
  toFun σ := a.toAlgHom.comp (σ.comp e.symm.toAlgHom)
  invFun σ := a.symm.toAlgHom.comp (σ.comp e.toAlgHom)
  left_inv σ := by ext;simp
  right_inv σ := by ext;simp

theorem exceptional_preprimitive_transfer (e : K ≃ₐ[ℚ] K') (a : L ≃ₐ[ℚ] L')
    (hp : IsPreprimitive (exceptionalAction K L).range (K →ₐ[ℚ] L)) :
    IsPreprimitive (exceptionalAction K' L').range (K' →ₐ[ℚ] L') := by
  classical
  let j := exceptionalEmbEquiv e a
  let φ (g : (exceptionalAction K L).range) : (exceptionalAction K' L').range :=
    ⟨(j.symm.trans g.val).trans j,by
      obtain ⟨_,u,rfl⟩ := g
      refine ⟨(a.symm.trans u).trans a,?_⟩
      ext σ x
      simp [exceptionalEmbEquiv,j,exceptionalAction]⟩
  let m : (K →ₐ[ℚ] L) →ₑ[φ] (K' →ₐ[ℚ] L') :=
    { toFun := j
      map_smul' := fun g x => by
        change j (g.val x) = j (g.val (j.symm (j x)))
        rw [j.symm_apply_apply] }
  exact IsPreprimitive.of_surjective (f := m) j.surjective

end Matrices

namespace Matrices
open NumberField Module Polynomial MulAction

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

theorem exceptional_full_order {n : ℕ} {f : ℚ[X]} (h : FullSymmetric n f) :
    n.factorial ≤ finrank ℚ f.SplittingField := by
  classical
  obtain ⟨P,he,a,ha,ht⟩ := h
  have heq : (∏ i,P i).map (algebraMap ℤ ℚ) = f := by simpa using he 0
  rw [← heq]
  change _ ≤ finrank ℚ (jointField P)
  have he' (σ : Equiv.Perm (Fin n)) :
      ∃ g : Gal(jointField P/ℚ), ∀ j, g (a 0 j) = a 0 (σ j) := by
    obtain ⟨g,hg⟩ := (show (fun _ => σ) ∈ rootAction (k := fun _ : Fin 1 => n) a
      by rw [ht];trivial)
    exact ⟨g,hg 0⟩
  choose v hv using he'
  have hi : Function.Injective v := by
    intro σ τ hst
    apply Equiv.ext;intro j
    have hh : a 0 (σ j) = a 0 (τ j) := by rw [←hv,←hv,hst]
    have hh' : (⟨0,σ j⟩ : Σ _ : Fin 1,Fin n) = ⟨0,τ j⟩ := ha.1 hh
    exact congrArg Sigma.snd hh'
  have hh := Nat.card_le_card_of_injective v hi
  rw [IsGalois.card_aut_eq_finrank,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at hh
  exact hh

theorem exceptional_proper_order {n : ℕ} {f : ℚ[X]} [h : Fact (Irreducible f)]
    (hd : f.natDegree = n) (P : ℤ[X]) (he : P.map (algebraMap ℤ ℚ) = f)
    (hbad : ¬FullSymmetric n f) : finrank ℚ f.SplittingField < n.factorial := by
  classical
  have : IsGalois ℚ f.SplittingField := {}
  have hp := exceptional_proper f hd P he hbad
  have hh : ¬Function.Surjective (exceptionalAction (AdjoinRoot f) f.SplittingField) :=
    fun hs => hp (MonoidHom.range_eq_top.mpr hs)
  have hi := exceptional_root_action_injective f
  have hu := lt_of_le_of_ne (Fintype.card_le_of_injective _ hi)
    (fun h => hh ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,h⟩).2)
  rw [Fintype.card_perm,exceptional_embedding_card,exceptional_root_degree,hd,
    ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank] at hu
  exact hu

end Matrices

namespace Matrices
open NumberField Module Polynomial MulAction

variable {K : Type*} [Field K] [NumberField K]

theorem exceptional_root_bound {x : K} {U : ℝ} (hb : house x ≤ U)
    (e : AdjoinRoot (minpoly ℚ x) ≃ₐ[ℚ] K) (z : ℂ)
    (hz : z ∈ ((minpoly ℚ x).map (algebraMap ℚ ℂ)).roots) : ‖z‖ ≤ U := by
  let p := minpoly ℚ x
  have hx := Algebra.IsIntegral.isIntegral (R := ℚ) x
  let hfact : Fact (Irreducible p) := ⟨minpoly.irreducible hx⟩
  let i := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ K) x (minpoly.aeval ℚ x)
  have he : finrank ℚ (AdjoinRoot p) = finrank ℚ K := e.toLinearEquiv.finrank_eq
  let j := AlgEquiv.ofBijective i ⟨i.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := i.toLinearMap) he).mp
      i.injective⟩
  have hii : j (AdjoinRoot.root p) = x := AdjoinRoot.liftAlgHom_root p (Algebra.ofId ℚ K) x (minpoly.aeval ℚ x)
  obtain ⟨φ,hφ⟩ := (AdjoinRoot.equiv ℂ ℚ p hfact.out.ne_zero).surjective ⟨z,hz⟩
  have hh : φ (AdjoinRoot.root p) = z := congrArg Subtype.val hφ
  have hu := exceptional_house_iff.mp hb (φ.comp j.symm.toAlgHom).toRingHom
  change ‖φ (j.symm x)‖ ≤ U at hu
  rwa [← hii, j.symm_apply_apply,hh] at hu

theorem exceptional_vieta {x : K} {U : ℝ} (hu : 0 ≤ U) (hb : house x ≤ U)
    (hi : IsIntegral ℤ x) (e : AdjoinRoot (minpoly ℚ x) ≃ₐ[ℚ] K)
    (k : ℕ) :
    |((minpoly ℤ x).coeff k:ℝ)| ≤ 2^((minpoly ℤ x).natDegree) *
      U^((minpoly ℤ x).natDegree-k) := by
  have hr (z : ℂ) (hz : z ∈ ((minpoly ℤ x).map (Int.castRingHom ℂ)).roots) : ‖z‖ ≤ U := by
    apply exceptional_root_bound hb e
    erw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hi,Polynomial.map_map]
    rwa [show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from Subsingleton.elim _ _]
  have hh := coeff_le_of_roots_le k (minpoly.monic hi) (IsAlgClosed.splits _) hr
  rw [coeff_map, Int.coe_castRingHom, Complex.norm_intCast,mul_comm] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.choose_le_two_pow _ _

end Matrices
