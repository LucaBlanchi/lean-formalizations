module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices

theorem fin_adjacent_abs_bound {n : ℕ} (t : Fin (n+1) → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i j, j.val=i.val+1 → |t j-t i| ≤ a) (i j : Fin (n+1)) :
    |t i-t j| ≤ n*a := by
  have step : ∀ d : ℕ, ∀ i j : Fin (n+1), i.val+d=j.val → |t j-t i| ≤ (d:ℝ)*a := by
    intro d
    induction d with
    | zero =>
      intro i j he
      have he' : i=j := Fin.ext (by omega)
      simp [he']
    | succ d ih =>
      intro i j he
      let k : Fin (n+1) := ⟨i.val+d,by omega⟩
      have hk : k.val+1=j.val := by dsimp [k]; omega
      have heq : t j-t i=(t j-t k)+(t k-t i) := by ring
      rw [heq]
      calc
        _ ≤ |t j-t k|+|t k-t i| := abs_add_le _ _
        _ ≤ a+(d:ℝ)*a := add_le_add (h k j hk.symm) (ih i k rfl)
        _ = _ := by push_cast; ring
  rcases le_total i.val j.val with hij | hji
  · have hh := step (j.val-i.val) i j (by omega)
    rw [abs_sub_comm] at hh
    refine hh.trans ?_
    apply mul_le_mul_of_nonneg_right _ ha
    exact_mod_cast (show j.val-i.val ≤ n by omega)
  · have hh := step (i.val-j.val) j i (by omega)
    refine hh.trans ?_
    apply mul_le_mul_of_nonneg_right _ ha
    exact_mod_cast (show i.val-j.val ≤ n by omega)

end Matrices
