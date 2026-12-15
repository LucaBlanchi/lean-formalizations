module

public import Matrices.FlagEntryCell
public import Matrices.FlagEndpoints
public import Matrices.FlagColumnSpan
public import Matrices.FlagChangedFrames

@[expose] public section


namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {r n : ℕ}

theorem unimodular_flag_columns (m : Fin r → ℕ)
    (W : ℕ → RatSpace (∑ i, m i)) (hw : Monotone W)
    (hd : ∀ a, finrank ℚ (W a) = ∑ j with j.val < a, m j) :
    ∃ γ : GL (Fin (∑ i, m i)) ℤ, HasFlagColumns m γ W := by
  let G := (1 : OrderedSquare m ℝ)
  have hu : IsUnit G := isUnit_one
  let e := matrixEuclideanEquiv hu
  obtain ⟨F⟩ := changedFlag_frames e W m rfl hw hd
  obtain ⟨L⟩ := flagLifts_nonempty F
  let b := (L.basis (changedLattice_full e) (by simp)).reindex (orderedBlockIndex m)
  obtain ⟨γ,hγ⟩ := matrix_euclidean_basis_gl hu b
  have hy : ∀ i j, L.y ((orderedBlockIndex m).symm j) i =
      (G * (integralGLMap _ γ).val) i j := by
    intro i j
    simpa only [b,Basis.reindex_apply,FlagLifts.basis_apply] using hγ i j
  refine ⟨γ,fun j => ?_⟩
  apply changed_columns_span hu (W j.val) (fun k => (flagLevel m k).val) j.val
    ((hd j.val).trans (flagLevel_card_lt m j.val).symm)
    γ (fun k => L.y ((orderedBlockIndex m).symm k)) _ hy
  intro k hk
  exact F.mono (Nat.succ_le_of_lt hk) (L.level _)

def flagExtension (F : Fin r → RatSpace n) (i : ℕ) :=
  flagEndpoints F ⟨min i (r+1),by omega⟩

@[simp] theorem flagExtension_at (F : Fin r → RatSpace n) (i : Fin (r+2)) :
    flagExtension F i.val = flagEndpoints F i := by
  unfold flagExtension
  congr 1
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))

@[simp] theorem flagExtension_inner (F : Fin r → RatSpace n) (i : Fin r) :
    flagExtension F i.succ.val = F i :=
  (flagExtension_at F i.succ.castSucc).trans (flagEndpoints_inner F i)

theorem flagExtension_rank {m : Fin (r+1) → ℕ} (F : Fin r → RatSpace n)
    (hs : flagSteps m ⊥ F) (hn : ∑ i, m i = n) (a : ℕ) :
    finrank ℚ (flagExtension F a) = ∑ j with j.val < a, m j := by
  by_cases ha : a ≤ r+1
  · induction a with
    | zero =>
      rw [show flagExtension F 0 = ⊥ from (flagExtension_at F 0).trans (flagEndpoints_zero F)]
      simp
    | succ a ih =>
      let i : Fin (r+1) := ⟨a,ha⟩
      have hh := flagEndpoints_rank F hs hn i
      rw [← flagExtension_at,← flagExtension_at] at hh
      change finrank ℚ (flagExtension F (a+1)) = finrank ℚ (flagExtension F a) + m i at hh
      rw [hh, ih (by omega)]
      exact prefix_sum_step m i
  · have hh : flagExtension F a = ⊤ := by
      unfold flagExtension
      rw [show (⟨min a (r+1),_⟩ : Fin (r+2)) = Fin.last (r+1) from
        Fin.ext (min_eq_right (le_of_not_ge ha)),flagEndpoints_last]
    rw [hh,finrank_top,finrank_pi,Fintype.card_fin,
      Finset.filter_true_of_mem (by intro j _; omega),hn]

theorem flagExtension_columns {m : Fin (r+1) → ℕ} (F : Fin r → RatSpace (∑ i, m i))
    (hs : flagSteps m ⊥ F) :
    ∃ γ : GL (Fin (∑ i, m i)) ℤ, HasFlagColumns m γ (flagExtension F) := by
  apply unimodular_flag_columns m _ _ (flagExtension_rank F hs rfl)
  intro i j hij
  exact flagEndpoints_monotone F hs (Fin.mk_le_mk.mpr (min_le_min_right _ hij))

end
end Matrices
