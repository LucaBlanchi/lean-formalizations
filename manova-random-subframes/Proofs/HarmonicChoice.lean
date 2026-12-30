module

public import Proofs.HarmonicGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {n : ℕ} [NeZero n] {U : Mat (Fin n)}

theorem harm_choose_aux (m t : ℕ) (h : U*Uᴴ=1) (hu : ∀ i j, ‖U i j‖^2 ≤ 4/n)
    (ht : t ≤ (positiveBand n).card) :
    ∃ T ⊆ positiveBand n, T.card=t ∧ fit (centre U (harmonics m T)) ≤
      ((t:ℝ)+1)*(21400/n) := by
  induction t with
  | zero =>
    refine ⟨∅,empty_subset _,rfl,?_⟩
    rw [centre_sum,harmonics_sum _ _ (empty_subset _),sum_empty,add_zero,Nat.cast_zero,
      zero_add,one_mul]
    split
    · have h0 := fit_change (0:Mat (Fin n)) _ (dir_small (U:=U)
        (by simpa only [Fintype.card_fin] using hu) 0)
      simp [fit,grad,diagEnergy,offFourth,tangent4,fro] at h0
      refine h0.trans ?_
      have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
      have hn' : 0 < (n:ℝ) := by positivity
      field_simp
      linarith
    simp [fit,diagEnergy,offFourth]
    positivity
  | succ t ih =>
    obtain ⟨T,ht',hc,hb⟩ := ih (by omega)
    obtain ⟨k,hk,hg⟩ := harm_step m h hu ht' (by omega)
    obtain ⟨hk1,hk2⟩ := mem_sdiff.mp hk
    refine ⟨insert k T,insert_subset hk1 ht',by rw [card_insert_of_notMem hk2,hc],?_⟩
    rw [Nat.cast_succ,add_mul (_+1),one_mul]
    exact hg.trans (add_le_add hb le_rfl)

theorem harm_choose (m : ℕ) (h : U*Uᴴ=1) (hu : ∀ i j, ‖U i j‖^2 ≤ 4/n)
    (hm : m < n) :
    ∃ T ⊆ positiveBand n, T.card=m/2 ∧ fit (centre U (harmonics m T)) ≤ 21400 := by
  obtain ⟨T,ht,hc,hb⟩ := harm_choose_aux m (m/2) h hu (band_size m hm)
  refine ⟨T,ht,hc,hb.trans ?_⟩
  have hn : (↑(m/2:ℕ):ℝ)+1 ≤ n := by exact_mod_cast (show m/2+1 ≤ n by omega)
  have hn0 := NeZero.pos n
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end ManovaMoments
