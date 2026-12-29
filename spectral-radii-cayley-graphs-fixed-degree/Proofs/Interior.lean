module
public import Proofs.TreeValue

@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

open Real

theorem wide : ∃ (D : ℕ) (u : ℝ), 0 ≤ u ∧ u ≤ D ∧ Icc (u-1) u ⊆ Y D := by
  obtain ⟨a,b,hab,_,h⟩ := one_interval 1000000000 (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(b-a))
  have p := sub_pos.mpr hab
  have hn' : 0 < n := by exact_mod_cast lt_trans (div_pos zero_lt_one p) hn
  let D := n*(1000000000*65)
  have hc : Icc (n*b-1) (n*b) ⊆ Y D := by
    intro x hx
    apply combinations h hn'
    exact ⟨by linarith [hx.1,(div_lt_iff₀ p).mp hn],hx.2⟩
  have hp := boundsY D (by unfold D;omega) (hc (right_mem_Icc.mpr (by linarith)))
  exact ⟨D,n*b,le_trans (by unfold tree;positivity) hp.1,hp.2,hc⟩

theorem middle {D : ℕ} {u : ℝ} (hi : Icc (u-1) u ⊆ Y D)
    (d : ℕ) (hd : D + 2 ≤ d) :
    Icc (u+tree (d-D)) (u + d - D) ⊆ Y d := by
  let e (j : ℕ) := u + d - D - j + tree j
  have block (j : ℕ) (hj : 2 ≤ j) (hjd : D+j ≤ d) :
      Icc (e j - 1) (e j) ⊆ Y d := by
    intro x hx
    obtain ⟨hl,hu⟩ := hx
    unfold e at hl hu
    have mem : x - tree j - ↑(d-(D+j)) ∈ Y D := by
      apply hi
      rw [Nat.cast_sub hjd, Nat.cast_add]
      exact ⟨by linarith, by linarith⟩
    have H := pad (add_Y D j _ _ mem (tree_Y j hj)) (d-(D+j))
    rw [Nat.add_sub_of_le hjd] at H
    convert H using 1
    ring
  have cover (j : ℕ) (hj : 2 ≤ j) (hjd : D+j ≤ d) :
      Icc (e j) (u + d - D) ⊆ Y d := by
    induction j, hj using Nat.le_induction with
    | base =>
      have he : e 2 = u + d - D := by norm_num [e, tree]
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
  have he : e (d-D) = u + tree (d-D) := by
    unfold e
    rw [Nat.cast_sub (show D ≤ d by omega)]
    ring
  rw [← he]
  exact cover _ (by omega) (by omega)

/-- Up to intervals of width O(1/d) next to the endpoints, a uniform
version of Theorem 1. Both endpoints themselves are attained. -/
theorem interior :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      atDegree d (tree d / d) ∧ atDegree d 1 ∧
        ∀ x ∈ Icc ((tree d + C) / d) (1 - C / d), atDegree d x := by
  obtain ⟨D,u,hu,hd,h⟩ := wide
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (D+3)] with d he
  have dp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd3 : 2 < (d:ℝ) := by exact_mod_cast (by omega : 2 < d)
  have ht : tree d < d := by
    have e := Real.sq_sqrt (by linarith : 0 ≤ (d:ℝ)-1)
    unfold tree
    nlinarith [sq_pos_of_pos (by linarith : 0 < (d:ℝ)-2),Real.sqrt_nonneg ((d:ℝ)-1)]
  refine ⟨Y_real (by omega) ht (tree_Y d (by omega)),ones _ (by omega),?_⟩
  intro x hx
  have h1 := (div_le_iff₀ dp).mp hx.1
  have h2 := (div_le_iff₀ dp).mp (show ((D:ℝ)+1)/d ≤ 1-x by linarith [hx.2])
  have hy : x*d ∈ Y d := middle h d (by omega)
    ⟨by linarith [tree_mono (Nat.sub_le d D)],by linarith⟩
  have hh := Y_real (by omega) (by linarith [Nat.cast_nonneg (α := ℝ) D] : x*d < d) hy
  rwa [mul_div_cancel_right₀ _ dp.ne'] at hh

end
end SpectralRadii.Walk
