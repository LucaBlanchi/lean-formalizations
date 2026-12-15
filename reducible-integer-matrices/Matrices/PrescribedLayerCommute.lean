module

public import Matrices.PrescribedRestrictedGL

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [NumberField K] {n a : ℕ}
    (e : Fin n ≃ Fin a × FiniteIndex K)

theorem layerAction_commutes (h : AdelicGL K a) (B : Matrix (Fin n) (Fin n) ℚ)
    (θ : K) (hb : ∀ x,rationalCoords e (B *ᵥ x) = θ • rationalCoords e x) :
    let d := layerAction e h
    Commute (B.map (algebraMap ℚ ℝ)) d.1.val ∧
      Commute (B.map (algebraMap ℚ (FinRing ℚ))) d.2.val := by
  by_cases ht : θ = 0
  · have hB : B = 0 := by
      apply Matrix.mulVec_injective
      funext x
      apply (rationalCoords e).injective
      rw [hb,ht,zero_smul,Matrix.zero_mulVec,map_zero]
    rw [hB,Matrix.map_zero,Matrix.map_zero] <;> try exact map_zero _
    exact ⟨Commute.zero_left _,Commute.zero_left _⟩
  let t := Units.mk0 θ ht
  let d := GeneralLinearGroup.scalar (Fin a) t
  have he : (restrictedGL e d).val = B := by
    apply Matrix.mulVec_injective
    funext x
    apply (rationalCoords e).injective
    change rationalCoords e (restrictEntries (rationalCoords e) (rationalCoords e) d.val *ᵥ x) = _
    rw [restrictEntries_mulVec,hb]
    change Matrix.scalar (Fin a) θ *ᵥ rationalCoords e x = θ • rationalCoords e x
    rw [Matrix.scalar_apply]
    funext i;rw [Matrix.mulVec_diagonal];rfl
  have hc : principalGLMap (𝓞 K) K a d * h = h * principalGLMap (𝓞 K) K a d := by
    change GeneralLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K))
      (GeneralLinearGroup.scalar (Fin a) t) * h = h * GeneralLinearGroup.map
        (algebraMap K (AdeleRing (𝓞 K) K)) (GeneralLinearGroup.scalar (Fin a) t)
    rw [GeneralLinearGroup.map_scalar,GeneralLinearGroup.scalar_commute]
  have H := congrArg (layerAction e) hc
  rw [map_mul,map_mul,layerAction_principal] at H
  rw [← he]
  exact ⟨congrArg (fun z : LayerGroup n => z.1.val) H,
    congrArg (fun z : LayerGroup n => z.2.val) H⟩

private theorem conj_drop {R : Type} [CommRing R] (g h : GL (Fin n) R)
    {A : Matrix (Fin n) (Fin n) R} (ha : Commute A h.val) :
    (g*h).val * A * (g*h).inv = g.val * A * g.inv := by
  change g.val * h.val * A * (h.inv * g.inv) = _
  rw [Matrix.mul_assoc g.val h.val,← ha.eq,← Matrix.mul_assoc g.val A,
    Matrix.mul_assoc (g.val * A),← Matrix.mul_assoc h.val,h.val_inv,Matrix.one_mul]

theorem layerTest_back (h : AdelicGL K a) (B : Matrix (Fin n) (Fin n) ℚ)
    (θ : K) (hb : ∀ x,rationalCoords e (B *ᵥ x) = θ • rationalCoords e x)
    {T : ℝ} {g : LayerGroup n} (ht : LayerTest B T (g * layerAction e h)) :
    LayerTest B T g := by
  obtain ⟨hr,hf⟩ := layerAction_commutes e h B θ hb
  obtain ⟨h₁,h₂⟩ := ht
  unfold orb at h₁
  rw [Matrix.inv_eq_left_inv (g * layerAction e h).1.inv_val,Prod.fst_mul,conj_drop _ _ hr] at h₁
  unfold FiniteTest at h₂
  rw [Prod.snd_mul,conj_drop _ _ hf] at h₂
  exact ⟨by unfold orb; rw [Matrix.inv_eq_left_inv g.1.inv_val];exact h₁,h₂⟩

end
end Matrices.Prescribed
