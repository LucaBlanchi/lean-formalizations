module
public import Proofs.Mesh

@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Lattice.Mesh
variable {M : Mesh} {u : M.Idx → V}

theorem gap {e : ℕ} (a b : M.Box e) (h : a ≠ b) :
    ∃ k, M.h e ≤ |M.middle ⟨e,a⟩ k - M.middle ⟨e,b⟩ k| := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  refine ⟨k,?_⟩
  have hp := M.pos e
  simp only [middle]
  rcases lt_or_gt_of_ne hk with hl|hl
  · have hh : ((a k).val : ℝ)+1 ≤ (b k).val := by exact_mod_cast hl
    apply le_trans _ (neg_le_abs _)
    nlinarith [mul_le_mul_of_nonneg_right hh hp.le]
  · have hh : ((b k).val : ℝ)+1 ≤ (a k).val := by exact_mod_cast hl
    apply le_trans _ (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_right hh hp.le]

theorem apart (hu : M.Near u) {i j : M.Idx} (h : i ≠ j) :
    ∃ k : Fin 4, M.h i.1 / 2 ≤ |u i k - u j k| := by
  have hi := M.strip hu i
  have hj := M.strip hu j
  have hw := M.width_le i.1
  rcases lt_trichotomy i.1 j.1 with h₁|h₁|h₁
  · exact ⟨0,le_trans (by linarith [side_lt h₁]) (le_abs_self (u i 0 - u j 0))⟩
  · obtain ⟨e,a⟩ := i
    obtain ⟨f,b⟩ := j
    change e = f at h₁
    subst f
    obtain ⟨k,hk⟩ := gap a b (by intro eq; exact h (by rw [eq]))
    have ha := abs_lt.mp (hu ⟨e,a⟩ k)
    have hb := abs_lt.mp (hu ⟨e,b⟩ k)
    refine ⟨k.castSucc,?_⟩
    simp only at ha hb ⊢
    rw [le_abs] at hk ⊢
    rcases hk with h'|h'
    · left; linarith
    · right; linarith
  · exact ⟨0,le_trans (by linarith [side_lt h₁,side_pos i.1]) (neg_le_abs (u i 0 - u j 0))⟩

theorem small_dot (hu : M.Near u) (unit : ∀ i, dot (u i) (u i) = 1)
    {i j : M.Idx} (h : i ≠ j) :
    |dot (u i) (u j)| ≤ 1 - 2 / (M.m i.1 : ℝ)^3 := by
  apply separated (unit i) (unit j)
  · obtain ⟨k,hk⟩ := apart hu h
    refine ⟨k,(M.angle i.1).trans ?_⟩
    rw [← sq_abs (u i k - u j k)]
    exact pow_le_pow_left₀ (by linarith [M.pos i.1]) hk _
  · refine ⟨0,(M.angle i.1).trans ?_⟩
    apply pow_le_pow_left₀
    · linarith [M.pos i.1]
    · linarith [M.strip hu i,M.strip hu j,side_pos j.1,M.width_le i.1,side_pos i.1]

end DiagonalAmalgam.Lattice.Mesh
