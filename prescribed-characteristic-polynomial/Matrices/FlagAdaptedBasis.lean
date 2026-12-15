module

public import Matrices.NestedSplit
public import Matrices.SplitBasis
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.EuclideanDomain.Int

@[expose] public section


/-! A single basis adapted to every term of a primitive flag. -/
namespace Matrices
open Module Submodule

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem splitBasis_span {P N : Submodule R M} [Free R (M ⧸ P)] (hle : P ≤ N)
    {α β : Type*} (b : Basis α R P) (c : Basis β R (M ⧸ P))
    (s : Set (α ⊕ β)) (hl : ∀ a, Sum.inl a ∈ s)
    (hr : span R (c '' {j | Sum.inr j ∈ s}) = N.map P.mkQ) :
    span R ((splitBasis P b c) '' s) = N := by
  let V := span R ((splitBasis P b c) '' s)
  have hp : P ≤ V := by
    have hu : (⊤ : Submodule R P) ≤ V.comap P.subtype := by
      rw [← b.span_eq]
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact subset_span ⟨.inl i, hl i, splitBasis_inl P b c i⟩
    exact fun x hx => hu (show (⟨x,hx⟩ : P) ∈ (⊤ : Submodule R P) from trivial)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i|j,hij,rfl⟩
    · rw [splitBasis_inl]
      exact hle (b i).property
    · change splitBasis P b c (.inr j) ∈ N
      rw [← nested_mem hle, mkQ_splitBasis_inr, ← hr]
      exact subset_span ⟨j,hij,rfl⟩
  · have hm : N.map P.mkQ ≤ V.map P.mkQ := by
      rw [← hr]
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact ⟨_, subset_span ⟨.inr j,hj,rfl⟩, mkQ_splitBasis_inr P b c j⟩
    have hh := Submodule.comap_mono (f := P.mkQ) hm
    rw [nested_comap hle, nested_comap hp] at hh
    exact hh

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M] [Free R M]

theorem flag_adapted_basis {r : ℕ} (L : Fin (r+1) → Submodule R M)
    (hL : Monotone L) (h0 : L 0 = ⊥) (ht : L (Fin.last r) = ⊤)
    (hf : ∀ i, Free R (M ⧸ L i)) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι R M) (level : ι → Fin r),
      ∀ i : Fin (r+1), span R (b '' {j | (level j).val < i.val}) = L i := by
  induction r generalizing M with
  | zero =>
    have he : (⊥ : Submodule R M) = ⊤ := h0.symm.trans ht
    have : Subsingleton M := by
      have hz (x : M) : x = 0 := (Submodule.mem_bot R).mp (he.symm ▸ (mem_top : x ∈ (⊤ : Submodule R M)))
      exact ⟨fun x y => (hz x).trans (hz y).symm⟩
    refine ⟨Empty, inferInstance, Basis.empty M, Empty.elim, ?_⟩
    intro i
    have hi : i = 0 := by omega
    simp [hi,h0]
  | succ r ih =>
    let P := L (Fin.succ 0)
    have hle (i : Fin (r+1)) : P ≤ L i.succ := hL (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))
    let T (i : Fin (r+1)) := (L i.succ).map P.mkQ
    have hT : Monotone T := fun _ _ hij => map_mono (hL (Fin.succ_le_succ_iff.mpr hij))
    have hT0 : T 0 = ⊥ := by
      change P.map P.mkQ = ⊥
      apply eq_bot_iff.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero P).mpr hx
    have hTt : T (Fin.last r) = ⊤ := by
      change (L (Fin.last (r+1))).map P.mkQ = ⊤
      rw [map_mkQ_eq_top, ht, sup_top_eq]
    have : Free R (M ⧸ P) := hf _
    have hTf (i) : Free R ((M ⧸ P) ⧸ T i) := by
      have := hf (Fin.succ i)
      exact nested_quotient_free (hle i)
    obtain ⟨β,hβ,c,level,hc⟩ := ih T hT hT0 hTt hTf
    let b := finBasis R P
    let lev : Fin (finrank R P) ⊕ β → Fin (r+1) := Sum.elim (fun _ => 0) (fun j => (level j).succ)
    refine ⟨_,inferInstance, splitBasis P b c, lev, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simp [h0]
    | succ i =>
      apply splitBasis_span (hle i) b c
      · intro a
        simp [lev]
      · simpa only [Set.mem_ofPred_eq, lev, Sum.elim_inr, Fin.val_succ, Nat.succ_lt_succ_iff] using hc i

end Matrices
