module

public import Proofs.Definitions
public import Proofs.Section

@[expose] public section

namespace ZeroSeminorm

noncomputable section

universe u v w y z
variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C]
  {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {C' : Type w} [NormedAddCommGroup C'] [NormedSpace ℝ C']
  {T' : Type y} [NormedAddCommGroup T'] [NormedSpace ℝ T']
  {ι : Type z} [Fintype ι]

/-- Ordinary primitives with bounded differential, retaining that differential. -/
def graph (b : T →L[ℝ] C) : @Submodule ℝ ((C →ₗ[ℝ] ℝ) × ↥(Exact b)) Real.semiring
    AddCommGroup.toAddCommMonoid inferInstance where
  carrier := {u | ∀ t, u.1 (b t) = u.2.val t}
  zero_mem' := fun _ => rfl
  add_mem' := by intro _ _ hf hg t; exact congrArg₂ (· + ·) (hf t) (hg t)
  smul_mem' := fun r _ hf t => congrArg (r • ·) (hf t)

set_option maxHeartbeats 450000 in
theorem restriction (b : T →L[ℝ] C) (b' : T' →L[ℝ] C')
    (i : C →L[ℝ] C') (j : T →L[ℝ] T') (h : ∀ t, i (b t) = b' (j t))
    (Θ : (C →ₗ[ℝ] ℝ) →ₗ[ℝ] C' →ₗ[ℝ] ℝ)
    (restrict : ∀ (f : C →ₗ[ℝ] ℝ) (u : T →L[ℝ] ℝ), (∀ t, f (b t) = u t) →
      ∃ g : C →L[ℝ] ℝ, ∀ t, Θ f (i (b t)) - u t = g (b t))
    (bounded : ∀ f : C →L[ℝ] ℝ, ∃ g : C' →L[ℝ] ℝ, ∀ c, Θ f.toLinearMap c = g c)
    (v : ι → C) (M : ℝ) (hM : 0 ≤ M)
    (estimate : ∀ (f : C →ₗ[ℝ] ℝ) (u : T →L[ℝ] ℝ), (∀ t, f (b t) = u t) →
      ∀ t', ‖Θ f (b' t')‖ ≤ M * (‖u‖ + ‖fun l => f (v l)‖) * ‖t'‖) :
    ∃ S : EH b →L[ℝ] EH b', ∀ x, restrictEH b b' i j h (S x) = x := by
  let D : graph b →ₗ[ℝ] ↥(Exact b) := (LinearMap.snd _ _ _).comp (graph b).subtype
  let ev : graph b →ₗ[ℝ] C →ₗ[ℝ] ℝ := (LinearMap.fst _ _ _).comp (graph b).subtype
  let test := fun t : T => (ContinuousLinearMap.apply ℝ ℝ t).comp (Exact b).subtypeL
  let H := fun x : graph b => M * (‖D x‖ + ‖fun l => ev x (v l)‖)
  let F := fun x : graph b => (Θ (ev x)).comp b'.toLinearMap
  have hF (x : graph b) (t : T') : ‖F x t‖ ≤ H x * ‖t‖ :=
    estimate (ev x) (D x).val x.property t
  let U : graph b →ₗ[ℝ] ↥(Exact b') := {
    toFun := fun x => ⟨(F x).mkContinuous (H x) (hF x), ⟨Θ (ev x),fun _ => rfl⟩⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro t
      change Θ (ev (x+y)) (b' t) = Θ (ev x) (b' t) + Θ (ev y) (b' t)
      rw [map_add, map_add, LinearMap.add_apply]
    map_smul' := by
      intro r x
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro t
      change Θ (ev (r • x)) (b' t) = r • Θ (ev x) (b' t)
      rw [map_smul, map_smul, LinearMap.smul_apply]
  }
  let A := (Boundaries b').mkQ.comp U
  have hD : Function.Surjective D := by
    intro x
    obtain ⟨f,hf⟩ := x.property
    exact ⟨⟨(f,x),hf⟩,rfl⟩
  refine split (P := graph b) (E := ↥(Exact b)) (G := EH b') (T := T) (C := C) (Boundaries b) (restrictEH b b' i j h) D hD b.toLinearMap ev test
    (fun x => x.property) ?_ v A ?_ ?_ ?_ M hM ?_
  · intro f hf
    exact ⟨⟨(f,0),hf⟩,rfl,rfl⟩
  · intro x
    obtain ⟨g,hg⟩ := restrict (ev x) (D x).val x.property
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨g, ?_⟩
    intro t
    change g (b t) = Θ (ev x) (b' (j t)) - (D x).val t
    rw [← h, ← hg]
  · intro x hx
    obtain ⟨f,hf⟩ := hx
    let u : graph b := ⟨(f.toLinearMap,x),hf⟩
    obtain ⟨g,hg⟩ := bounded f
    refine ⟨u, rfl, ?_⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨g,fun t => (hg (b' t)).symm⟩
  · intro x hx hl
    have hu : U x = 0 := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro t
      have hh := hF x t
      have he : (fun l => ev x (v l)) = 0 := funext hl
      rw [show H x = 0 by simp [H, hx, he], zero_mul] at hh
      exact norm_le_zero_iff.mp hh
    rw [LinearMap.comp_apply, hu, map_zero]
  · intro x
    refine (Submodule.Quotient.norm_mk_le (Boundaries b') (U x)).trans ?_
    change ‖(F x).mkContinuous (H x) (hF x)‖ ≤ H x
    have hHx : 0 ≤ H x := mul_nonneg hM
      (add_nonneg (norm_nonneg (D x)) (norm_nonneg (fun l => ev x (v l))))
    exact LinearMap.mkContinuous_norm_le (F x) hHx (hF x)

end
end ZeroSeminorm
