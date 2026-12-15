module

public import Matrices.FlagEntryAdapted

@[expose] public section

namespace Matrices.Prescribed
open Matrix Submodule Module
noncomputable section
set_option maxHeartbeats 1000000
variable {r : ℕ} (m : Fin r → ℕ)

def colsFlag (η : GL (Fin (∑ i,m i)) ℚ) (a : ℕ) :=
  span ℚ (η.val.col '' {j | (flagLevel m j).val < a})

theorem colsFlag_mono (η : GL (Fin (∑ i,m i)) ℚ) : Monotone (colsFlag m η) :=
  fun _ _ hab => span_mono (Set.image_mono fun _ h => lt_of_lt_of_le h hab)

theorem colsFlag_rank (η : GL (Fin (∑ i,m i)) ℚ) (a : ℕ) :
    finrank ℚ (colsFlag m η a) = ∑ i with i.val < a,m i := by
  have hh : Function.LeftInverse (η⁻¹).val.mulVec η.val.mulVec := by
    intro x
    rw [mulVec_mulVec,Units.inv_mul,one_mulVec]
  have hv := (Matrix.mulVec_injective_iff (M:=η.val)).mp hh.injective
  exact (finrank_prefix_span hv (fun i => (flagLevel m i).val) a).trans
    (flagLevel_card_lt m a)

theorem columns_upper (η : GL (Fin (∑ i,m i)) ℚ) (γ : GL (Fin (∑ i,m i)) ℤ)
    (had : HasFlagColumns m γ (colsFlag m η)) (i j) (hij : flagLevel m j < flagLevel m i) :
    (((GeneralLinearGroup.map (Int.castRingHom ℚ) γ)⁻¹ * η).val) i j = 0 := by
  let k := (flagLevel m i).castSucc
  let Q := GeneralLinearGroup.map (Int.castRingHom ℚ) γ
  let f : (Fin (∑ i,m i) → ℚ) →ₗ[ℚ] ℚ :=
    (LinearMap.proj i).comp (Q⁻¹).val.toLin'
  have hf : colsFlag m η k.val ≤ LinearMap.ker f := by
    rw [← had k]
    apply span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    have hne : i ≠ t := by
      intro he
      subst t
      exact lt_irrefl (flagLevel m i).val ht
    change ((Q⁻¹).val * Q.val) i t = 0
    simp [hne]
  exact hf (subset_span (show η.val.col j ∈ η.val.col '' {j | (flagLevel m j).val < k.val} from
    ⟨j,hij,rfl⟩))

theorem integral_flag_split (η : GL (Fin (∑ i,m i)) ℚ) :
    ∃ (γ : GL (Fin (∑ i,m i)) ℤ) (p : GL (Fin (∑ i,m i)) ℚ),
      HasFlagColumns m γ (colsFlag m η) ∧ η = GeneralLinearGroup.map (Int.castRingHom ℚ) γ * p ∧
        ∀ i j,flagLevel m j < flagLevel m i → p.val i j = 0 := by
  obtain ⟨γ,h⟩ := unimodular_flag_columns m _ (colsFlag_mono m η) (colsFlag_rank m η)
  exact ⟨γ,_,h,(mul_inv_cancel_left _ _).symm,columns_upper m η γ h⟩

end
end Matrices.Prescribed
