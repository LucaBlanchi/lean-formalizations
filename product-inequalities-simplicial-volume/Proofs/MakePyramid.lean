module

public import Proofs.Pyramid
public import Proofs.Upper

@[expose] public section
open Finset Equiv
namespace ProductVolume.Singular
noncomputable section
open Chain Rectangle

variable {p q n : ℕ} {K L : Family} {T D : ℝ}

theorem sample_relative (h : Co (product K L) (n+1)) (hc : Closed h) (hb : BoundedBy h 1)
    (x : C K (p+2)) (hx : bd K (p+1) x = 0)
    (y : C L (q+2)) (hy : bd L (q+1) y = 0) :
    Relative (sample (alternating h) (alt K (p+2) x) (alt L (q+2) y)) (‖x‖ * ‖y‖) where
  bound u := (sample_bound _ (alt_bound _ hb) _ _ _).trans
    (mul_le_mul (norm_alt_le x) (norm_alt_le y) (norm_nonneg _) (norm_nonneg _))
  row i u hu := by
    let v : Path (n+1) (q+2) (n+1) := fun j => (j,(u j).2)
    have e : sample (alternating h) (alt K (p+2) x) (alt L (q+2) y) u =
        sample (alternating h) (rest K (Prod.fst ∘ u) (alt K (p+2) x)) (alt L (q+2) y) v :=
      sample_rows _ _ _ (Prod.fst ∘ u) v
    rw [e,rest_alt_missing x hx (Prod.fst ∘ u) i hu]
    simp [sample]
  col i u hu := sample_omit _ _ _ _ (rest_alt_missing y hy _ i hu)
  closed u := sample_closed _ (alt_closed _ hc) _ _ u

theorem make_pyramid (h : Co (product K L) (n+1)) (hc : Closed h) (hb : BoundedBy h 1)
    (x : C K (p+2)) (hx : bd K (p+1) x = 0)
    (z : C K (p+3)) (hz : rest K (0 : Fin (p+3)).succAbove z = alt K (p+2) x)
    (hs : rest K (swap 0 1) z = -z) (hn : ‖z‖ ≤ ‖x‖)
    (y : C L (q+2)) (hy : bd L (q+1) y = 0) :
    Pyramid (sample (alternating h) (balancedLift z) (alt L (q+2) y)) (‖x‖ * ‖y‖)
      (alternating h (fromGrid K L (stair (p+2) (q+2) (n+1)) (alt K (p+2) x) (alt L (q+2) y))
        - ((n.choose (p+1) : ℝ) - 1) * (‖x‖ * ‖y‖)) where
  bound u := (sample_bound _ (alt_bound _ hb) _ _ _).trans
    (mul_le_mul ((balanced_bound z).trans hn) (norm_alt_le y) (norm_nonneg _) (norm_nonneg _))
  skew u := by rw [sample_rows,balanced_skew z hs];simp [sample]
  base i j ne u := by rw [sample_rows,balanced_perm z i j ne];simp [sample]
  col i j ne u := by rw [sample_cols,rest_alt_swap y i j ne];simp [sample]
  absent i u hu := sample_omit _ _ _ _ (rest_alt_missing y hy _ i hu)
  alt i j ne u := sample_swap _ _ _ i j ne u
  closed u := sample_closed _ (alt_closed _ hc) _ _ u
  lower := by
    intro s u hu
    have H := sample_relative h hc hb x hx y hy
    refine le_trans ?_ (oneCell hu H (by
      constructor
      · intro w;rw [lin_basis];exact H.bound _
      · intro w i j ne
        rw [lin_basis,lin_basis]
        exact sample_swap _ _ _ i j ne w))
      |>.trans ?_
    · rw [sample_lin]
    · have he := balanced_marginal z x hz
      rw [Fin.succAbove_zero] at he
      rw [sample_rows,he]

/-- Comparison with an arbitrary finite certificate on bipyramid tables. -/
theorem pyramid_chain {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : C (singular X) (p+2)) (hx : bd (singular X) (p+1) x = 0)
    (y : C (singular Y) (q+2)) (hy : bd (singular Y) (q+1) y = 0)
    (η : ℝ) (ht : ∀ F : Path (p+3) (q+2) (p+1+(q+1)+1) → ℝ,
      ∀ T D : ℝ, 0 ≤ T → Pyramid F T D → D ≤ (1-η)*T) :
    ‖times (by omega) (cl x hx) (cl y hy)‖ ≤
      (((p+1+(q+1)).choose (p+1) : ℝ) - η) * ‖x‖ * ‖y‖ := by
  rw [←cl_alt x hx,←cl_alt y hy,times_cl,volume_cl]
  let a := alt (singular X) (p+2) x
  let b := alt (singular Y) (q+2) y
  have ha : bd (singular X) (p+1) a = 0 := by unfold a; rw [bd_alt,hx,map_zero]
  have hb : bd (singular Y) (q+1) b = 0 := by unfold b; rw [bd_alt,hy,map_zero]
  let m := p+1+(q+1)
  obtain ⟨u,uc,ub,ue⟩ := norming (shuffle a b)
  let h := u.comp (together X Y (m+1))
  have hc : Closed h := by
    intro w
    rw [LinearMap.comp_apply,bd_together]
    exact uc _
  have hn : BoundedBy h 1 := by
    intro w
    rw [LinearMap.comp_apply,together,bind_basis]
    exact ub _
  obtain ⟨z,hz,hs,hn'⟩ := skew_lift _ (rest_alt_face x hx 0)
  have he := ht _ _ _ (by positivity)
    (make_pyramid h hc hn x hx z hz hs (hn'.le.trans (norm_alt_le x)) y hy)
  change h (alt (paired X Y) (m+1) (cross _ _ (p+1) (q+1) a b)) - _ ≤ _ at he
  rw [alt_cycles _ hc _ (cross_cycle (by omega) _ _ ha hb)] at he
  change u (shuffle a b) - _ ≤ _ at he
  rw [ue] at he
  change volume _ _ (shuffle a b) ≤ _
  linarith only [he]

theorem pyramid_transfer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Hom X (p+1)) (b : Hom Y (q+1)) (η : ℝ)
    (hη : η ≤ ((p+1+(q+1)).choose (p+1) : ℝ))
    (ht : ∀ F : Path (p+3) (q+2) (p+1+(q+1)+1) → ℝ,
      ∀ T D : ℝ, 0 ≤ T → Pyramid F T D → D ≤ (1-η)*T) :
    ‖times (by omega) a b‖ ≤ (((p+1+(q+1)).choose (p+1) : ℝ) - η) * ‖a‖ * ‖b‖ := by
  have hd := sub_nonneg.mpr hη
  refine upper_inf (by positivity) b ?_
  intro y hy he
  rw [mul_right_comm]
  refine upper_inf (by positivity) a ?_
  intro x hx he'
  rw [←he,←he',mul_right_comm]
  exact pyramid_chain _ hx _ hy η ht

end
end ProductVolume.Singular
