module

public import Matrices.JointIrreducible
public import Matrices.KernelDim
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

public import Matrices.LineEntryMinimum
public import Matrices.IntegerHyperplane
public import Matrices.PrimitiveLineHeight
public import Matrices.FlagEntryLift
public import Matrices.FlagDimRank

@[expose] public section


namespace Matrices
open Matrix Submodule Module
noncomputable section

variable {n : ℕ} {v : Fin n → ℤ}

theorem PrimitiveVector.line_map_le (hv : PrimitiveVector v) (A : Matrix (Fin n) (Fin n) ℤ) :
    (integerLine v).map (A.map (Int.castRingHom ℚ)).toLin' ≤ integerLine v ↔
      ∃ m : ℤ,A *ᵥ v = m • v := by
  rw [map_le_iff_le_comap,integerLine,span_le,Set.singleton_subset_iff]
  change A.map (Int.castRingHom ℚ) *ᵥ castRatVec (Fin n) v ∈ integerLine v ↔ _
  rw [← castRatVec_mulVec]
  change A *ᵥ v ∈ rationalSection (integerLine v) ↔ _
  rw [integerLine,hv.section_span,mem_span_singleton]
  exact exists_congr (fun _ => eq_comm)

theorem mem_hyperplane_section (z : Fin n → ℤ) :
    z ∈ rationalSection (integerHyperplane v) ↔ dotProduct z v = 0 := by
  rw [mem_rationalSection,mem_integerHyperplane,dotProduct_comm,dotProduct]
  change (∑ i,(v i:ℚ)*(z i:ℚ))=0 ↔ _
  norm_cast

def lineLastFactor (n : ℕ) :=
  (n:ℝ) * max 1 (((n-1 : ℕ):ℝ) * 2^(n-1) * 2^(n-1))

def cellLastFactor (D : ℕ) := (D:ℝ) * ((D:ℝ) * 2^D * 2^D)

theorem line_entry_radius (hn : 2 ≤ n) (hv : PrimitiveVector v)
    (l : Fin n → Fin 2) (γ : GL (Fin n) ℤ)
    (hγ : ∀ A : Matrix (Fin n) (Fin n) ℤ,
      (∃ m : ℤ,A *ᵥ v = m • v) ↔ ∀ i j,l j < l i → ((γ⁻¹).val * A * γ.val) i j = 0)
    (e : EuclideanSpace ℝ (FlagEntry l) ≃L[ℝ] EuclideanSpace ℝ (FlagEntry l))
    (he : ∀ z, ‖e (intPoint z)‖ = frob ((flagIntMatrix l γ z).map (Int.castRingHom ℝ))) :
    latticeCellRadius (entryLattice e) ≤
      cellLastFactor (Fintype.card (FlagEntry l)) * lineLastFactor n * orthogonalLastMinimum v := by
  let i : Fin n := ⟨0,by omega⟩
  have hp : 0 < Fintype.card (FlagEntry l) := Fintype.card_pos_iff.mpr ⟨⟨(i,i),le_rfl⟩⟩
  have hh := line_entry_successive l γ v _ (mem_hyperplane_section (v := v)) hγ e he hp
  dsimp only at hh
  rw [hv.hyperplane_finrank,show n - 1 - 1 = n - 2 by omega] at hh
  have hm : 1 ≤ orthogonalLastMinimum v :=
    one_le_section_successive _ (by rw [hv.hyperplane_finrank]; omega)
  let a := ((n-1 : ℕ):ℝ) * 2^(n-1) * 2^(n-1)
  have he' : successive (entryLattice e) (Fintype.card (FlagEntry l)-1) ≤
      lineLastFactor n * orthogonalLastMinimum v := by
    refine hh.trans ?_
    unfold lineLastFactor
    rw [mul_assoc (n:ℝ),← mul_assoc _ (2^(_ : ℕ) : ℝ) (successive _ _)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hm
    · exact mul_le_mul_of_nonneg_right (le_max_right _ a) (zero_le_one.trans hm)
  rw [latticeCellRadius,finrank_euclideanSpace]
  rw [mul_assoc (cellLastFactor _) (lineLastFactor _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he' (by unfold cellLastFactor; positivity))
  simp only [cellLastFactor,mul_assoc,le_refl]

variable (m : Fin 2 → ℕ)

theorem line_entry_card (hm : m 0 = 1) :
    Fintype.card (FlagEntry (flagLevel m)) = (∑ i,m i)^2 - (∑ i,m i) + 1 := by
  rw [flagEntry_card (flagLevel_fiber m), upperPair_sum (fun i j => m i * m j)]
  simp [Finset.sum_filter,Fin.sum_univ_two,hm]
  have hsq : 1 + m 1 ≤ (1 + m 1)^2 := by nlinarith
  omega

theorem line_flag_coordinates (hm : m 0 = 1)
    {w : Fin (∑ i,m i) → ℤ} (hw : PrimitiveVector w) :
    ∃ γ : GL (Fin (∑ i,m i)) ℤ, HasFlagColumns m γ (flagExtension (fun _ : Fin 1 => integerLine w)) ∧
      ∀ A : OrderedSquare m ℤ, (∃ k : ℤ,A *ᵥ w = k • w) ↔
        ∀ i j,flagLevel m j < flagLevel m i → ((γ⁻¹).val * A * γ.val) i j = 0 := by
  let F : Fin 1 → RatSpace (∑ i,m i) := fun _ => integerLine w
  have h0 : castRatVec _ w ≠ 0 := by
    intro he
    exact hw.ne_zero (castRatVec_injective (he.trans (map_zero _).symm))
  have hs : flagSteps m ⊥ F := by
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    change (⊥ : RatSpace (∑ i,m i)) ≤ integerLine w ∧
      finrank ℚ (integerLine w) = finrank ℚ (⊥ : RatSpace (∑ i,m i)) + m 0
    exact ⟨bot_le,by rw [integerLine,finrank_span_singleton h0,finrank_bot,zero_add,hm]⟩
  obtain ⟨γ,hγ⟩ := flagExtension_columns F hs
  have hh : ∀ i : Fin 3, span ℚ ((fun j k => (γ k j : ℚ)) ''
      {j | (flagLevel m j).val < i.val}) = flagEndpoints F i :=
    fun j => (hγ j).trans (flagExtension_at F j)
  refine ⟨γ,hγ,fun A => ?_⟩
  rw [← adapted_conjugate_iff _ γ _ hh,← hw.line_map_le A]
  constructor
  · intro h i
    cases i using Fin.lastCases with
    | last => rw [flagEndpoints_last]; exact le_top
    | cast j =>
      cases j using Fin.cases with
      | zero => rw [Fin.castSucc_zero,flagEndpoints_zero,Submodule.map_bot]
      | succ k => rw [flagEndpoints_inner]; exact h
  · intro h
    simpa only [flagEndpoints_inner,F] using h (Fin.castSucc (Fin.succ (0:Fin 1)))

end
end Matrices
namespace Matrices

open Matrix Module Submodule Polynomial

def FullLineGalois (n : ℕ) (p : ℚ[X]) : Prop :=
  ∃ f : Fin 2 → ℚ[X], (f 0).Monic ∧ (f 0).natDegree = 1 ∧
    (f 1).Monic ∧ (f 1).natDegree = n-1 ∧ p = f 0 * f 1 ∧
    RationalFullGalois ![1,n-1] f

theorem FullLineGalois.unique_line {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℚ} (h : FullLineGalois n A.charpoly) :
    ∃! W : RatSpace n, finrank ℚ W = 1 ∧ W.map A.toLin' ≤ W := by
  obtain ⟨f,hf,hd,hg,he,hc,hs⟩ := h
  have hmf : ∀ i,(f i).Monic ∧ (f i).natDegree = (![1,n-1] : Fin 2 → ℕ) i := by
    intro i
    fin_cases i
    · exact ⟨hf,hd⟩
    · exact ⟨hg,he⟩
  have hi := hs.irreducible hmf 1 (show 0 < n-1 by omega)
  have hc' : IsCoprime (f 0) (f 1) := by
    apply IsCoprime.symm
    apply hi.coprime_iff_not_dvd.mpr
    intro hu
    have := natDegree_le_of_dvd hu hf.ne_zero
    omega
  have hchar := (Matrix.charpoly_toLin' A).trans hc
  let W := LinearMap.ker (aeval A.toLin' (f 0))
  have hw : finrank ℚ W = 1 := (primary_kernel_finrank hc' hchar).trans hd
  refine ⟨W,⟨hw,map_le_iff_le_comap.mpr (fun x hx => maps_ker_aeval _ _ x hx)⟩,?_⟩
  rintro U ⟨hu,ha⟩
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [hu,hw])
  intro x hx
  by_cases h0 : x = 0
  · rw [h0]; exact W.zero_mem
  have hu' : span ℚ ({x} : Set (Fin n → ℚ)) = U :=
    Submodule.eq_of_le_of_finrank_le (span_le.mpr (Set.singleton_subset_iff.mpr hx)) (by
      rw [hu,finrank_span_singleton h0])
  have hy : A.toLin' x ∈ span ℚ ({x} : Set (Fin n → ℚ)) :=
    by rw [hu']; exact ha ⟨x,hx,rfl⟩
  obtain ⟨c,hc₀⟩ := mem_span_singleton.mp hy
  have eval0 : A.toLin'.charpoly.eval c = 0 := by
    apply (smul_eq_zero.mp (show A.toLin'.charpoly.eval c • x = 0 from ?_)).resolve_right h0
    rw [← Module.End.aeval_apply_of_mem_apply_eq_smul hc₀.symm,LinearMap.aeval_self_charpoly]
    rfl
  rw [hchar,eval_mul] at eval0
  have hne : (f 1).eval c ≠ 0 := by
    intro hz
    have hdv := dvd_iff_isRoot.mpr (show (f 1).IsRoot c from hz)
    have hh := natDegree_le_of_dvd
      (((irreducible_X_sub_C c).associated_of_dvd hi hdv).symm.dvd)
      (irreducible_X_sub_C c).ne_zero
    rw [natDegree_X_sub_C] at hh
    omega
  change aeval A.toLin' (f 0) x = 0
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hc₀.symm,(mul_eq_zero.mp eval0).resolve_right hne,zero_smul]

end Matrices
