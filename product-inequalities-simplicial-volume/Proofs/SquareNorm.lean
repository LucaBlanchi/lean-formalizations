module

public import Proofs.SquareClasses

@[expose] public section

namespace ProductVolume.Singular

open Chain
noncomputable section

variable {K : Family} {n : ℕ}

theorem scaled_square {f : Co K 3} (hf : Closed f) {t : ℝ} (ht : 0 < t)
    (b : BoundedBy f t) :
    BoundedBy (alternating (internal (alternating f) (alternating f))) (5/12*t^2) := by
  let g := t⁻¹ • f
  have hg : Closed g := by intro x; simp [g,hf x]
  have bg : BoundedBy g 1 := by
    intro x
    rw [show g = t⁻¹ • f by rfl,LinearMap.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_one]
    exact b _
  have E : internal (alternating f) (alternating f) =
      t^2 • internal (alternating g) (alternating g) := by
    apply lin_ext;intro z
    simp only [internal_basis,LinearMap.smul_apply,smul_eq_mul,alternating,LinearMap.comp_apply,g]
    field_simp
  intro z
  rw [E,alternating,LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul,abs_mul,
      abs_of_nonneg (sq_nonneg _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
  change |alternating (internal (alternating g) (alternating g)) (basis z)| ≤ _
  rw [internal_alt]
  exact square_point hg bg _

theorem seminorm_nonneg (f : Co K (n+1)) : 0 ≤ classNorm f :=
  Real.sInf_nonneg (fun _ h => h.1)

theorem bounds.higher {f : Co K (n+1)} (b : bounded f) {t : ℝ} (ht : classNorm f < t) :
    ∃ g, sameClass g f ∧ BoundedBy g t := by
  obtain ⟨c,hc,B⟩ := b
  have h : (bounds f).Nonempty := ⟨c,hc,f,sameClass.refl _,B⟩
  obtain ⟨u,⟨_,g,hg,bg⟩,hu⟩ := exists_lt_of_csInf_lt h ht
  exact ⟨g,hg,fun x => (bg x).trans hu.le⟩

theorem one_square {f : Co K 3} (hf : Closed f) (b : bounded f)
    {t : ℝ} (ht : classNorm f < t) : classNorm (internal f f) ≤ 5/12*t^2 := by
  have ht' := (seminorm_nonneg _).trans_lt ht
  obtain ⟨g,hg,bg⟩ := bounds.higher b ht
  have hc := hg.closed hf
  have B : bounded g := ⟨t,ht'.le,bg⟩
  have a := alternating_bounded B
  have c := alt_closed _ hc
  refine csInf_le (show BddBelow (bounds (internal f f)) from ⟨0,fun _ h => h.1⟩)
    ⟨by positivity,_,?_,scaled_square hc ht' bg⟩
  exact (sameClass.alt (internal_closed c c) (bounded_internal a a)).trans
    (((sameClass.alt hc B).trans hg).square c hf a b)

theorem square_estimate {f : Co K 3} (hf : Closed f) (b : bounded f) :
    classNorm (internal f f) ≤ 5/12*(classNorm f)^2 := by
  by_contra! h
  let c := classNorm (internal f f) * (12/5)
  have hc : classNorm f ^ 2 < c := by unfold c;linarith
  have hs : classNorm f < Real.sqrt c := by
    have := Real.sq_sqrt ((sq_nonneg _).trans hc.le)
    nlinarith [Real.sqrt_nonneg c]
  obtain ⟨t,h₁,h₂⟩ := exists_between hs
  have := one_square hf b h₁
  have H := sq_lt_sq' (show -Real.sqrt c < t by linarith [seminorm_nonneg f]) h₂
  rw [Real.sq_sqrt ((sq_nonneg _).trans hc.le)] at H
  unfold c at H
  linarith

end
end ProductVolume.Singular
