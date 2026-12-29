module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
open Set Filter
namespace SpectralRadii

noncomputable def tree (d : ℕ) : ℝ := 2 * Real.sqrt ((d : ℝ) - 1)

theorem tree_mono : Monotone tree := by
  intro i j h
  unfold tree
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub
    (by exact_mod_cast h) le_rfl)) (by norm_num)

variable {Y : ℕ → Set ℝ}

/-- Taking m identical factors widens the one-sided interval by m. -/
theorem widen (add : ∀ i j x y, x ∈ Y i → y ∈ Y j → x + y ∈ Y (i+j))
    (D : ℕ) (ε : ℝ) (h : Icc ((D : ℝ)-ε) D ⊆ Y D)
    (m : ℕ) (hm : 0 < m) :
    Icc ((↑(m*D : ℕ) : ℝ)-m*ε) ↑(m*D : ℕ) ⊆ Y (m*D) := by
  intro z hz
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let t := z / (m : ℝ)
  have ht : t ∈ Y D := by
    apply h
    obtain ⟨hl,hu⟩ := hz
    push_cast at hl hu
    exact ⟨(le_div_iff₀ hm').mpr (by nlinarith), (div_le_iff₀ hm').mpr (by nlinarith)⟩
  have multiple (n : ℕ) (hn : 0 < n) : n*t ∈ Y (n*D) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h0 : n = 0
      · subst n; simpa using ht
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      exact add _ _ _ _ (ih (by omega)) ht
  simpa [t, mul_div_cancel₀ _ hm'.ne'] using multiple m hm

/-- An infinite marking can be padded by any number of extra generators
by taking the product with the complete graph on one more vertex. -/
theorem splice (add : ∀ i j x y, x ∈ Y i → y ∈ Y j → x + y ∈ Y (i+j))
    (pad : ∀ i b : ℕ, ∀ x ∈ Y i, x + b ∈ Y (i+b))
    (free : ∀ j, 2 ≤ j → tree j ∈ Y j)
    (D : ℕ) (hi : Icc ((D : ℝ)-1) D ⊆ Y D)
    (d : ℕ) (hd : D + 2 ≤ d) :
    Icc ((D : ℝ)+tree (d-D)) d ⊆ Y d := by
  let e (j : ℕ) := (d : ℝ) - j + tree j
  have block (j : ℕ) (hj : 2 ≤ j) (hjd : D+j ≤ d) :
      Icc (e j - 1) (e j) ⊆ Y d := by
    intro x hx
    obtain ⟨hl,hu⟩ := hx
    unfold e at hl hu
    have mem : x - tree j - ↑(d-(D+j)) ∈ Y D := by
      apply hi
      rw [Nat.cast_sub hjd, Nat.cast_add]
      exact ⟨by linarith, by linarith⟩
    have H := pad (D+j) (d-(D+j)) _ (add D j _ _ mem (free j hj))
    rw [Nat.add_sub_of_le hjd] at H
    convert H using 1
    ring
  have cover (j : ℕ) (hj : 2 ≤ j) (hjd : D+j ≤ d) :
      Icc (e j) d ⊆ Y d := by
    induction j, hj using Nat.le_induction with
    | base =>
      have he : e 2 = d := by norm_num [e, tree]
      rw [he, Icc_self]
      exact singleton_subset_iff.mpr (block 2 le_rfl hjd (by rw [he]; exact ⟨by linarith, le_rfl⟩))
    | succ j hj ih =>
      intro x hx
      obtain ⟨hl,hu⟩ := hx
      rcases le_total (e j) x with h|h
      · exact ih (by omega) ⟨h,hu⟩
      apply block j hj (by omega)
      refine ⟨?_,h⟩
      have hm := tree_mono (Nat.le_succ j)
      unfold e at *
      rw [Nat.cast_succ] at hl
      linarith
  have he : e (d-D) = D + tree (d-D) := by
    unfold e
    rw [Nat.cast_sub (show D ≤ d by omega)]
    ring
  rw [← he]
  exact cover _ (by omega) (by omega)

theorem spectrum_from_ends
    (add : ∀ i j x y, x ∈ Y i → y ∈ Y j → x + y ∈ Y (i+j))
    (pad : ∀ i b : ℕ, ∀ x ∈ Y i, x + b ∈ Y (i+b))
    (free : ∀ j, 2 ≤ j → tree j ∈ Y j)
    (bounds : ∀ d, 2 ≤ d → Y d ⊆ Icc (tree d) d)
    (low : ∀ C : ℝ, 0 < C → ∀ᶠ d : ℕ in atTop, Icc (tree d) (tree d + C) ⊆ Y d)
    (high : ∃ D : ℕ, ∃ ε : ℝ, 0 < ε ∧ Icc ((D : ℝ)-ε) D ⊆ Y D) :
    ∀ᶠ d : ℕ in atTop, Y d = Icc (tree d) d := by
  obtain ⟨D, ε, hε, h⟩ := high
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hm' : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hw := widen add D ε h m (by exact_mod_cast hm')
  have hi : Icc ((↑(m*D : ℕ) : ℝ)-1) ↑(m*D : ℕ) ⊆ Y (m*D) :=
    (Icc_subset_Icc_left (sub_le_sub_left ((div_lt_iff₀ hε).mp hm).le _)).trans hw
  filter_upwards [eventually_ge_atTop (m*D+2), low ((m*D : ℕ) + 1) (by positivity)] with d hd hlow
  apply Subset.antisymm (bounds d (by omega))
  intro x hx
  rcases le_total x (tree d + ((m*D : ℕ) + 1 : ℝ)) with h1|h1
  · exact hlow ⟨hx.1,h1⟩
  apply splice add pad free _ hi d hd
  exact ⟨by linarith [tree_mono (Nat.sub_le d (m*D))],hx.2⟩

end SpectralRadii
