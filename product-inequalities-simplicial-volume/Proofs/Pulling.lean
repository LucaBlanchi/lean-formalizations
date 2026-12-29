module

public import Proofs.Bridge

@[expose] public section
open Finset
namespace ProductVolume.Singular.Rectangle
noncomputable section
open Chain

variable {a b p q n : ℕ} {T : ℝ}

theorem coincide (w : Pick (p+1) (q+1)) {F : Path (p+1) (q+1) (n+1) → ℝ}
    (h : Relative F T) (e : n = p+q) :
    lin F (tile w (n+1) (p+1) (q+1) id id) =
      lin F (stair (p+1) (q+1) (n+1)) := by
  have E := congrArg (lin F) (bridge_eq w n (p+1) (q+1) id id (by omega))
  have rx (i : Fin (p+1)) :
      lin F (bridge w n p (q+1) (id ∘ i.succAbove) id) = 0 := by
    refine local_bridge w n _ _ _ _ _ ?_
    intro u hu
    rw [lin_basis]
    refine h.row i u ?_
    intro k
    obtain ⟨j,l,hj⟩ := mem_region_iff.mp (hu k)
    rw [←hj]
    exact i.succAbove_ne j
  have ry (i : Fin (q+1)) :
      lin F (bridge w n (p+1) q id (id ∘ i.succAbove)) = 0 := by
    refine local_bridge w n _ _ _ _ _ ?_
    intro u hu
    rw [lin_basis]
    refine h.col i u ?_
    intro k
    obtain ⟨j,l,hj⟩ := mem_region_iff.mp (hu k)
    rw [←hj]
    exact i.succAbove_ne l
  simp only [Pi.sub_apply,map_sub,h.closed_lin,placed_id,diff,rows,cols,map_add,map_sum,
    map_smul,rx,ry,smul_zero,sum_const_zero,add_zero,sub_zero] at E
  exact sub_eq_zero.mp E.symm

/-- An alternating test functional on a fixed ambient grid. -/
structure Probe (L : Box a b n →ₗ[ℝ] ℝ) (T : ℝ) : Prop where
  bound : ∀ u, |L (basis u)| ≤ T
  alt : ∀ (u : Path a b n) (i j : Fin n), i ≠ j →
    L (basis (u ∘ Equiv.swap i j)) = -L (basis u)

theorem Probe.coneAt {L : Box a b (n+1) →ₗ[ℝ] ℝ} (h : Probe L T) (v : V a b) :
    Probe (L.comp (Rectangle.join v n)) T where
  bound u := by rw [LinearMap.comp_apply,join_basis];exact h.bound _
  alt u i j ne := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,join_basis,join_basis,
      ←h.alt _ i.succ j.succ (by simpa using ne)]
    congr 2
    funext l
    cases l using Fin.cases with
    | zero =>
      rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
        (Fin.succ_ne_zero _).symm,Fin.cons_zero,Fin.cons_zero]
    | succ l =>
      have e : Equiv.swap i.succ j.succ l.succ = (Equiv.swap i j l).succ := by
        by_cases H : l = i
        · subst l; simp
        by_cases H' : l = j
        · subst l; simp
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa using H) (by simpa using H'),
          Equiv.swap_apply_of_ne_of_ne H H']
      simp [e]

theorem Probe.repeat_zero {L : Box a b (n+2) →ₗ[ℝ] ℝ} (h : Probe L T) (v : V a b)
    (z : Box a b n) : L (join v (n+1) (join v n z)) = 0 := by
  have e : (L.comp (join v (n+1))).comp (join v n) = 0 := by
    apply lin_ext
    intro u
    rw [LinearMap.comp_apply,LinearMap.comp_apply,join_basis,join_basis,LinearMap.zero_apply]
    let r : Path a b (n+2) := Fin.cons v (Fin.cons v u : Path a b (n+1))
    have hr : r ∘ Equiv.swap 0 1 = r := by
      funext i
      by_cases h0 : i = 0
      · subst i
        rw [Function.comp_apply,Equiv.swap_apply_left]
        change r (0 : Fin (n+1)).succ = r 0
        simp [r]
      by_cases h1 : i = 1
      · subst i
        rw [Function.comp_apply,Equiv.swap_apply_right]
        change r 0 = r (0 : Fin (n+1)).succ
        simp [r]
      rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h0 h1]
    have H := h.alt r 0 1 (by simp)
    rw [hr] at H
    change L (basis r) = 0
    linarith
  exact DFunLike.congr_fun e z

theorem Probe.other {L : Box a b (n+2) →ₗ[ℝ] ℝ} (h : Probe L T) (w : Pick a b)
    (x : Fin p → Fin a) (y : Fin q → Fin b) (s : Finset (V a b))
    (hs : region x y ⊆ s) (hv : w.get s ∈ region x y) :
    L (join (w.get s) (n+1) (tile w (n+1) p q x y)) = 0 := by
  rw [tile]
  dsimp only
  split
  · rw [map_zero,map_zero]
  · rw [w.persist s _ hs hv]
    exact h.repeat_zero _ _

end
end ProductVolume.Singular.Rectangle
