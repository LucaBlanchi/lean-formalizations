module

public import Matrices.FlagLogIntegral
public import Matrices.GapPiTail

@[expose] public section


namespace Matrices
open Real MeasureTheory
noncomputable section

variable {r : ℕ}

def flagGapTailBox (d : Fin r → ℕ) (T c D a : ℝ) (j : Σ i, Fin (d i)) :
    Set ((i : Fin r) → Fin (d i) → ℝ) :=
  Set.univ.pi fun i => Set.univ.pi fun k => Set.Icc (if (⟨i,k⟩ : Σ i,Fin (d i))=j then a else -c) (D*log T)

theorem flag_gaps_tail (d : Fin r → ℕ) (j : Σ i, Fin (d i))
    {T c D a : ℝ} (ht : 1 ≤ T) (hc : 0 ≤ c) (hd : 0 ≤ D) (ha : 0 ≤ a) :
    (∫ v in flagGapTailBox d T c D a j, ∏ i,gapWeight T (v i)) ≤
      (D*log T*T⁻¹+exp (-a))*(c+D+exp c)^((∑ i,d i)-1) := by
  classical
  have h := gap_pi_tail j ht hc hd ha
  rw [volume_pi,Measure.restrict_pi_pi,integral_fintype_prod_eq_prod
    (fun (_ : Σ i, Fin (d i)) (t : ℝ) => max T⁻¹ (exp (-t)))] at h
  have he : (∫ v in flagGapTailBox d T c D a j, ∏ i,gapWeight T (v i)) =
      ∏ z : (Σ i, Fin (d i)), ∫ t in Set.Icc (if z=j then a else -c) (D*log T),
        max T⁻¹ (exp (-t)) := by
    rw [flagGapTailBox,volume_pi,Measure.restrict_pi_pi,integral_fintype_prod_eq_prod
      (fun i => @gapWeight (d i) T),Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    exact gap_box_integral T _
  rw [he]
  simpa only [Fintype.card_sigma,Fintype.card_fin] using h

end
end Matrices
