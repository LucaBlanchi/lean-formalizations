module

public import Proofs.Projection

@[expose] public section

namespace ZeroSeminorm

noncomputable section

universe u v w y z l
variable {P : Type u} [AddCommGroup P] [Module ℝ P]
  {E : Type v} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type w} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
  {C : Type y} [AddCommGroup C] [Module ℝ C]
  {T : Type z} [AddCommGroup T] [Module ℝ T]
  {ι : Type l} [Fintype ι]

theorem finite_image (a : P →ₗ[ℝ] G) (l : P →ₗ[ℝ] (ι → ℝ))
    (h : ∀ x, l x = 0 → a x = 0) : FiniteDimensional ℝ a.range := by
  obtain ⟨s,hs⟩ := l.rangeRestrict.exists_rightInverse_of_surjective l.range_rangeRestrict
  have he (x : P) : a (s (l.rangeRestrict x)) = a x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply h
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val (LinearMap.congr_fun hs (l.rangeRestrict x)))
  apply Submodule.finiteDimensional_of_le (S₂ := (a.comp s).range)
  intro x hx
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hx
  exact LinearMap.mem_range.mpr ⟨_, he x⟩

/-- Split the boundary map on its image and extend the splitting to all chains
by an algebraic projection. No continuity of the filling operator is needed. -/
theorem fill (b : T →ₗ[ℝ] C) :
    ∃ L : C →ₗ[ℝ] T, ∀ t, b (L (b t)) = b t := by
  obtain ⟨r, hr⟩ := b.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr b.range.subtype_injective)
  obtain ⟨s, hs⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  refine ⟨s.comp r, ?_⟩
  intro t
  have hr' : r (b t) = b.rangeRestrict t := LinearMap.congr_fun hr (b.rangeRestrict t)
  rw [LinearMap.comp_apply, hr']
  exact congrArg Subtype.val (LinearMap.congr_fun hs (b.rangeRestrict t))

/-- Subtract an ordinary cocycle so that the values of a primitive on the
given finite set of chains are controlled by the norm of its differential. -/
theorem normalize (D : P →ₗ[ℝ] E) (b : T →ₗ[ℝ] C)
    (ev : P →ₗ[ℝ] C →ₗ[ℝ] ℝ) (test : T → E →L[ℝ] ℝ)
    (pair : ∀ f t, ev f (b t) = test t (D f))
    (all : ∀ u : C →ₗ[ℝ] ℝ, (∀ t, u (b t) = 0) → ∃ f, D f = 0 ∧ ev f = u)
    (v : ι → C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f, ∃ g, D g = D f ∧ ‖fun i => ev g (v i)‖ ≤ K * ‖D f‖ := by
  obtain ⟨L, hL⟩ := fill b
  let op : E →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi (fun i => test (L (v i)))
  refine ⟨‖op‖, norm_nonneg _, ?_⟩
  intro f
  let u := ev f - (ev f).comp (b.comp L)
  have hu (t : T) : u (b t) = 0 := by
    change ev f (b t) - ev f (b (L (b t))) = 0
    rw [hL, sub_self]
  obtain ⟨z,hz,he⟩ := all u hu
  refine ⟨f-z, by rw [map_sub, hz, sub_zero], ?_⟩
  have hid : (fun i => ev (f-z) (v i)) = op (D f) := by
    funext i
    rw [map_sub, he]
    change ev f (v i) - (ev f (v i) - ev f (b (L (v i)))) = test _ _
    rw [sub_sub_cancel, pair]
  rw [hid]
  exact op.le_opNorm _

end
end ZeroSeminorm
