module

public import Matrices.FlagLogSmall
public import Matrices.EntryRadius
public import Matrices.FlagNumericBound

@[expose] public section


namespace Matrices
open Real Finset

theorem flag_small_entry_radius {r : ℕ} (d : Fin (r+1) → ℕ) {T B D : ℝ}
    (ht : 1 ≤ T) (hl : 4*((∑ i,flagSizes d i : ℕ):ℝ)*log 2 ≤ log T)
    (t : ∀ i,Fin (d i+1) → ℝ) (hs : t ∈ flagLogRegion d T B D)
    (hc : t ∈ flagSmallGaps d (log T/(4*((∑ i,flagSizes d i : ℕ):ℝ))))
    (i : Fin (r+1)) (j k : Fin (d i+1)) :
    T^((1:ℝ)/4) ≤ T*(exp (t i k)/exp (t i j)) := by
  have hn : d i+1 ≤ ∑ j,flagSizes d j :=
    single_le_sum (f := flagSizes d) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hn' : (d i+1:ℝ) ≤ ((∑ j,flagSizes d j : ℕ):ℝ) := by exact_mod_cast hn
  have hlog := log_nonneg ht
  apply entry_radius_ge_quarter (t i) ht
  · have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_right (by gcongr) h2) hl
  · intro a b hab
    refine ⟨reduced_log_gap _ _ (hs.2.2 i a b (by omega)),?_⟩
    let q : Fin (d i) := ⟨a.val,by omega⟩
    have heq : q.castSucc=a := Fin.ext rfl
    have heq' : q.succ=b := Fin.ext (by dsimp [q]; omega)
    have hgap := hc ⟨i,q⟩
    rw [heq,heq'] at hgap
    refine hgap.trans ?_
    exact div_le_div_of_nonneg_left hlog (by positivity) (by gcongr)

end Matrices
