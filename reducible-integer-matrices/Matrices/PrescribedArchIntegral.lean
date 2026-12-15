module

public import Matrices.PrescribedArchBound
public import Matrices.PrescribedAlgebraDiscr

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory Polynomial
open scoped ENNReal
noncomputable section

variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] {a : ℕ}

def archAction (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E)) : ArchAdelicGL E a →* GL ι ℝ where
  toFun h := ((placeMatrix u (archGLSplit E a h)).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (placeMatrix_regular u _))).unit
  map_one' := by
    apply Units.ext
    change placeMatrix u (archGLSplit E a 1) = 1
    rw [map_one,placeMatrix_one]
  map_mul' h k := by
    apply Units.ext
    change placeMatrix u (archGLSplit E a (h*k)) =
      placeMatrix u (archGLSplit E a h) * placeMatrix u (archGLSplit E a k)
    rw [map_mul,placeMatrix_mul]

theorem measurable_archAction (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E)) : Measurable (archAction u) := by
  apply real_val_embedding.measurable_comp_iff.mp
  exact ((continuous_placeMatrix u).comp (archGLSplit E a).continuous).measurable

def orbitCost (n a k : ℕ) (T d : ℝ) :=
  cost n k * (ENNReal.ofReal T ^ (a^2*k.choose 2) *
    ENNReal.ofReal ((Real.sqrt |d| ^ (a^2))⁻¹))

theorem arch_gl_integral (ha : 0 < a) (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E))
    (b : PowerBasis ℚ E) {B : Matrix ι ι ℚ} (hb : ∀ x,u (B *ᵥ x) = b.gen • u x)
    {n : ℕ} (hn : Fintype.card ι ≤ n) {T : ℝ} (ht : 0 < T)
    {F : GL ι ℝ → ℝ≥0∞} (hf : Measurable F)
    (hs : ∀ G,F G ≠ 0 → frob (orb (B.map (algebraMap ℚ ℝ)) G.val) ≤ T)
    {C : ℝ≥0∞}
    (hc : ∀ G,(∫⁻ h,F (G * archAction u h) ∂archAdelicHaar E a) ≤ C) :
    (∫⁻ G,F G ∂realGLHaar ι) ≤
      orbitCost n a (finrank ℚ E) T (Algebra.discr ℚ b.basis : ℝ) * C := by
  let f := Function.extend Units.val F (fun _ => 0)
  have he (G : GL ι ℝ) : f G.val = F G := Units.val_injective.extend_apply _ _ _
  have hm : Measurable f := real_val_embedding.measurable_extend hf measurable_const
  have hh : ∀ G, f G ≠ 0 → G.det ≠ 0 ∧ frob (orb (B.map (algebraMap ℚ ℝ)) G) ≤ T := by
    intro G hG
    by_cases h : IsUnit G
    · exact ⟨isUnit_iff_ne_zero.mp (G.isUnit_iff_isUnit_det.mp h),
        hs h.unit ((he h.unit).symm.trans_ne hG)⟩
    exact (hG (Function.extend_apply' F _ G h)).elim
  have hk : ∀ G : Matrix ι ι ℝ, G.det ≠ 0 →
      (∫⁻ h,f (G * (archCentral u hb).act h) ∂archAdelicHaar E a) ≤ C := by
    intro G hG
    let P := (G.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hG)).unit
    exact (lintegral_congr (μ := archAdelicHaar E a)
      (fun h => he (P * archAction u h))).le.trans (hc P)
  have h := arch_bound ha u b hb hn ht f hm hh C hk
  rw [← (realGL_mass _).lintegral_comp hm,archFactor,archPower,natDegree_map,
    b.natDegree_minpoly,← b.finrank,power_abs_discr] at h
  simp only [he] at h
  exact h

end
end Matrices.Prescribed
