module

public import Matrices.FlagEntryAdapted
public import Matrices.FlagIntegralModel
public import Matrices.Region
public import Mathlib.Data.ZMod.Basic

@[expose] public section


namespace Matrices
open Matrix Module Submodule
noncomputable section

variable {r n p : ℕ}

theorem flagEntry_lift [NeZero p] (m : Fin r → ℕ) (B : FlagDiagonal m (ZMod p)) :
    ∃ v : FlagEntry (flagLevel m) → ℤ, ∀ z i,
      (orderedBlocks m (entryMat (flagLevel m) (v + p • z)) i i).map
        (Int.castRingHom (ZMod p)) = B i := by
  let e := orderedBlockIndex m
  let D := blockDiagonal' B
  let v : FlagEntry (flagLevel m) → ℤ :=
    fun a => ((D (e.symm a.val.1) (e.symm a.val.2)).val : ℤ)
  refine ⟨v,fun z i => ?_⟩
  ext j k
  have hh : flagLevel m (e ⟨i,j⟩) ≤ flagLevel m (e ⟨i,k⟩) := by simp [e,flagLevel]
  change (Int.castRingHom (ZMod p)) (entryMat (flagLevel m) _ (e ⟨i,j⟩) (e ⟨i,k⟩)) = _
  rw [entryMat,Matrix.of_apply,dite_eq_left hh]
  simp [v,D,nsmul_eq_mul]

theorem flagIntMatrix_region (b : Body) (A : Matrix (Fin n) (Fin n) ℤ) {T : ℝ}
    (h : frob (A.map (Int.castRingHom ℝ)) ≤ T) : InRegion b T (A.map (Int.castRingHom ℚ)) := by
  constructor
  · intro i j
    exact ⟨A i j,rfl,(frob_entry _ i j).trans h⟩
  · intro _
    have hh := pow_le_pow_left₀ (frob_nonneg _) h 2
    rw [frob_sq] at hh
    simpa using hh

variable (m : Fin (r+1) → ℕ) (F : Fin r → RatSpace (∑ i, m i))
    (γ : GL (Fin (∑ i, m i)) ℤ) (had : HasFlagColumns m γ (flagExtension F))

include had in
theorem flagIntMatrix_invariant (z : FlagEntry (flagLevel m) → ℤ) (i : Fin r) :
    (F i).map (((flagIntMatrix (flagLevel m) γ z).map (Int.castRingHom ℚ)).toLin') ≤ F i := by
  have hh : ∀ i : Fin (r+2), span ℚ ((fun j k => (γ k j : ℚ)) ''
      {j | (flagLevel m j).val < i.val}) = flagEndpoints F i :=
    fun j => (had j).trans (flagExtension_at F j)
  have he := (adapted_conjugate_iff _ _ _ hh (flagIntMatrix (flagLevel m) γ z)).mpr
  rw [← flagEndpoints_inner F i]
  apply he _ i.succ.castSucc
  intro a b hab
  simp only [flagIntMatrix, ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
  simp only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  simp [entryMat,hab.not_ge]

end
end Matrices
