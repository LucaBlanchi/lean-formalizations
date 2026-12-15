module

public import Matrices.AdaptedUnimodular
public import Matrices.RationalToReal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section


namespace Matrices
open Matrix Module Submodule

variable {n r : ℕ}

theorem realSpan_span (s : Set (Fin n → ℚ)) :
    realSpan (span ℚ s) = span ℝ (rationalToReal n '' s) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    have hx : rationalToReal n x.val ∈ (span ℚ s).map (rationalToReal n) :=
      ⟨x.val,x.property,rfl⟩
    rw [Submodule.map_span] at hx
    exact span_le_restrictScalars ℚ ℝ _ hx
  · apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact subset_span ⟨⟨x,subset_span hx⟩,rfl⟩

variable (γ : GL (Fin n) ℤ)

noncomputable def unimodularRealBasis : Basis (Fin n) ℝ (Fin n → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun j k => (γ k j : ℝ))
    (Matrix.linearIndependent_cols_of_isUnit (GeneralLinearGroup.map (Int.castRingHom ℝ) γ).isUnit)
    (finrank_pi ℝ).symm

@[simp] theorem unimodularRealBasis_apply (j k : Fin n) :
    unimodularRealBasis γ j k = (γ k j : ℝ) := by
  unfold unimodularRealBasis basisOfLinearIndependentOfCardEqFinrank'
  exact congrFun (congrFun (Basis.coe_mk _ _) j) k

theorem realSpan_unimodular (s : Set (Fin n)) :
    realSpan (span ℚ ((fun j k => (γ k j : ℚ)) '' s)) =
      span ℝ (unimodularRealBasis γ '' s) := by
  rw [realSpan_span, ← Set.image_comp]
  have he : rationalToReal n ∘ (fun j k => (γ k j : ℚ)) = ⇑(unimodularRealBasis γ) := by
    funext j k
    simp [rationalToReal]
  rw [he]

theorem unimodularRealBasis_finrank (s : Set (Fin n)) [Fintype s] :
    finrank ℝ (span ℝ (unimodularRealBasis γ '' s)) = Fintype.card s := by
  rw [← Set.range_domRestrict]
  exact finrank_span_eq_card ((unimodularRealBasis γ).linearIndependent.comp
    (fun x : s => x.val) Subtype.val_injective)

variable (P : Fin (r+1) → Submodule ℚ (Fin n → ℚ))

theorem adapted_unimodular_real (hP : Monotone P) (h0 : P 0 = ⊥) (ht : P (Fin.last r) = ⊤) :
    ∃ (g : GL (Fin n) ℤ) (level : Fin n → Fin r), ∀ i : Fin (r+1),
      span ℚ ((fun j k => (g k j : ℚ)) '' {j | (level j).val < i.val}) = P i ∧
      span ℝ ((fun j k => (g k j : ℝ)) '' {j | (level j).val < i.val}) = realSpan (P i) ∧
      finrank ℝ (realSpan (P i)) = finrank ℚ (P i) ∧
      finrank ℚ (P i) = Fintype.card {j // (level j).val < i.val} := by
  obtain ⟨g,level,hg⟩ := adapted_unimodular P hP h0 ht
  refine ⟨g,level,fun i => ⟨hg i,?_,realSpan_finrank _,?_⟩⟩
  · rw [← hg i, realSpan_unimodular]
    have he : (fun j k => (g k j : ℝ)) = ⇑(unimodularRealBasis g) := by
      funext j k
      exact (unimodularRealBasis_apply g j k).symm
    rw [he]
  · rw [← realSpan_finrank, ← hg i, realSpan_unimodular]
    exact unimodularRealBasis_finrank g _

end Matrices
