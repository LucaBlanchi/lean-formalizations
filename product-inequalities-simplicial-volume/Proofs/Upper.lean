module

public import Proofs.Realize
public import Proofs.Homology
public import Proofs.TwoSaving

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p q n : ℕ}

theorem cl_alt (x : C (singular X) (p+1)) (hx : bd (singular X) p x = 0) :
    cl (alt (singular X) (p+1) x) (by rw [bd_alt,hx,map_zero]) = cl x hx := by
  refine cl_eq.mpr ⟨H _ _ x,?_⟩
  rw [homotopy,hx,map_zero,sub_zero]

theorem upper_chain (x : C (singular X) (p+2)) (hx : bd (singular X) (p+1) x = 0)
    (y : C (singular Y) (q+2)) (hy : bd (singular Y) (q+1) y = 0)
    {D : ℝ} (ht : ∀ g : Path (p+3) (q+2) (p+1+(q+1)+1) → ℝ,
      Table g (‖x‖ * ‖y‖) → |readHalf g (stair (p+2) (q+2) (p+1+(q+1)+1))| ≤ D) :
    ‖times (by omega) (cl x hx) (cl y hy)‖ ≤ D := by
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
  have H := apply_table h hc hn x hx y hy ht
  change |h (alt (paired X Y) (m+1) (cross _ _ (p+1) (q+1) a b))| ≤ D at H
  rw [alt_cycles _ hc _ (cross_cycle (by omega) _ _ ha hb)] at H
  change |u (shuffle a b)| ≤ D at H
  rw [ue] at H
  exact (le_abs_self _).trans H

theorem upper_inf {d D : ℝ} (hd : 0 ≤ d) (a : Hom X p)
    (h : ∀ (x : C (singular X) (p+1)) (hx : bd (singular X) p x = 0),
      cl x hx = a → D ≤ d * ‖x‖) : D ≤ d * ‖a‖ := by
  rcases hd.eq_or_lt with he|hd
  · have H := h _ (represent_cycle a) (cl_represent a)
    simpa [←he] using H
  by_contra! hlt
  let W := LinearMap.range (bd (singular X) (p+1))
  obtain ⟨y,hy,hy'⟩ := Submodule.Quotient.norm_mk_lt (W.mkQ (represent a))
    (show 0 < D / d - ‖a‖ by rw [sub_pos,lt_div_iff₀' hd];exact hlt)
  have he : W.mkQ (y - represent a) = 0 := by
    rw [map_sub, show W.mkQ y = W.mkQ (represent a) from hy, sub_self]
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero W).mp he
  have hc := bd_bd b
  rw [hb,map_sub,represent_cycle,sub_zero] at hc
  have H := h y hc ((cl_eq.mpr ⟨b,hb⟩).trans (cl_represent a))
  have hnorm : ‖W.mkQ (represent a)‖ = ‖a‖ := volume_repr _
  change ‖y‖ < ‖W.mkQ (represent a)‖ + _ at hy'
  rw [hnorm] at hy'
  exact not_lt_of_ge H ((lt_div_iff₀' hd).mp (by linarith))

theorem upper_transfer (a : Hom X (p+1)) (b : Hom Y (q+1)) {D : ℝ} (hd : 0 ≤ D)
    (ht : ∀ T : ℝ, 0 ≤ T → ∀ g : Path (p+3) (q+2) (p+1+(q+1)+1) → ℝ,
      Table g T → |readHalf g (stair (p+2) (q+2) (p+1+(q+1)+1))| ≤ D*T) :
    ‖times (by omega) a b‖ ≤ D * ‖a‖ * ‖b‖ := by
  refine upper_inf (by positivity) b ?_
  intro y hy he
  rw [mul_right_comm]
  refine upper_inf (by positivity) a ?_
  intro x hx he'
  rw [←he,←he',mul_assoc,mul_comm ‖y‖]
  exact upper_chain x hx y hy (ht _ (by positivity))

/-- Stronger than the saving of one stated in Theorem 1.2 in bidegree
(2,q). The improvement is uniform in q, including the base case. -/
theorem upper_two (a : Hom X 2) (b : Hom Y (q+2)) :
    ‖times (by omega) a b‖ ≤ (((2+(q+2)).choose 2 : ℝ) - 3/2) * ‖a‖ * ‖b‖ := by
  refine upper_transfer a b ?_ ?_
  · have E : (6:ℝ) ≤ ((2+(q+2)).choose 2 : ℝ) := by
      exact_mod_cast (show 6 ≤ (2+(q+2)).choose 2 from
        Nat.choose_le_choose 2 (show 4 ≤ 2+(q+2) by omega))
    linarith
  · intro T t
    rw [show 2+(q+2) = q+4 by omega]
    exact fun _ h => Table.two q t h

end
end ProductVolume.Singular
