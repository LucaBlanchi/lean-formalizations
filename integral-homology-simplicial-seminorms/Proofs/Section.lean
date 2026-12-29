module

public import Proofs.Normalize
public import Mathlib.Tactic.Linarith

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

/-- Remove the ambiguity in extending an ordinary primitive. The assumption
on the tests is an equality of classes, not merely vanishing of the seminorm. -/
theorem remove_ambiguity (B : Submodule ℝ E) (r : G →ₗ[ℝ] E ⧸ B)
    (D : P →ₗ[ℝ] E) (A : P →ₗ[ℝ] G) (l : P →ₗ[ℝ] (ι → ℝ))
    (hr : ∀ f, r (A f) = B.mkQ (D f))
    (hz : ∀ f, D f = 0 → l f = 0 → A f = 0) :
    ∃ Q : G →L[ℝ] G, (∀ f, r (Q (A f)) = B.mkQ (D f)) ∧
      ∀ f g, D f = D g → Q (A f) = Q (A g) := by
  let a := A.domRestrict D.ker
  let W := a.range
  have : FiniteDimensional ℝ W := finite_image a (l.domRestrict D.ker)
    (fun f h => hz f.val (LinearMap.mem_ker.mp f.property) h)
  obtain ⟨q,hq⟩ := projection W
  let Q := ContinuousLinearMap.id ℝ G - W.subtypeL.comp q
  have hQ (w : W) : Q w.val = 0 := by
    change w.val - (q w.val).val = 0
    rw [hq, sub_self]
  have hw (w : W) : r w.val = 0 := by
    obtain ⟨f, hf⟩ := LinearMap.mem_range.mp w.property
    rw [← hf]
    change r (A f.val) = 0
    rw [hr, LinearMap.mem_ker.mp f.property, map_zero]
  refine ⟨Q, ?_, ?_⟩
  · intro f
    change r (A f - (q (A f)).val) = _
    rw [map_sub, hr, hw, sub_zero]
  · intro f g h
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub]
    have hfg : f-g ∈ D.ker := LinearMap.mem_ker.mpr (by rw [map_sub, h, sub_self])
    exact hQ ⟨_, LinearMap.mem_range.mpr ⟨⟨f-g,hfg⟩, rfl⟩⟩

/-- Abstract bounded section theorem for exact bounded cohomology. -/
theorem split (B : Submodule ℝ E) (r : G →ₗ[ℝ] E ⧸ B)
    (D : P →ₗ[ℝ] E) (hD : Function.Surjective D)
    (b : T →ₗ[ℝ] C) (ev : P →ₗ[ℝ] C →ₗ[ℝ] ℝ) (test : T → E →L[ℝ] ℝ)
    (pair : ∀ f t, ev f (b t) = test t (D f))
    (all : ∀ u : C →ₗ[ℝ] ℝ, (∀ t, u (b t) = 0) → ∃ f, D f = 0 ∧ ev f = u)
    (v : ι → C) (A : P →ₗ[ℝ] G)
    (hr : ∀ f, r (A f) = B.mkQ (D f))
    (hb : ∀ x ∈ B, ∃ f, D f = x ∧ A f = 0)
    (hz : ∀ f, D f = 0 → (∀ i, ev f (v i) = 0) → A f = 0)
    (M : ℝ) (hM : 0 ≤ M) (hA : ∀ f, ‖A f‖ ≤ M * (‖D f‖ + ‖fun i => ev f (v i)‖)) :
    ∃ S : E ⧸ B →L[ℝ] G, ∀ x, r (S x) = x := by
  let l := LinearMap.pi (fun i => (LinearMap.applyₗ (v i)).comp ev)
  obtain ⟨Q,hQ,hQ'⟩ := remove_ambiguity B r D A l hr
    (fun f h h' => hz f h (fun i => congrFun h' i))
  obtain ⟨K,hK,hg⟩ := normalize D b ev test pair all v
  obtain ⟨s,hs⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  have hs' (x : E) : D (s x) = x := LinearMap.congr_fun hs _
  let F := Q.toLinearMap.comp (A.comp s)
  have hf (x : E) : ‖F x‖ ≤ ‖Q‖ * (M * (1+K)) * ‖x‖ := by
    obtain ⟨g, h1, h2⟩ := hg (s x)
    change ‖Q (A (s x))‖ ≤ _
    rw [hQ' _ _ h1.symm, mul_assoc]
    refine (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg Q))
    rw [mul_assoc, add_mul, one_mul]
    rw [hs'] at h1 h2
    exact (hA g).trans (mul_le_mul_of_nonneg_left (add_le_add (congrArg norm h1).le h2) hM)
  let F' := F.mkContinuous _ hf
  have h0 : B ≤ F'.toLinearMap.ker := by
    intro x hx
    obtain ⟨f,hf',ha⟩ := hb x hx
    apply LinearMap.mem_ker.mpr
    change Q (A (s x)) = 0
    rw [hQ' _ f ((hs' x).trans hf'.symm), ha, map_zero]
  refine ⟨B.liftQL F' h0, ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := B.mkQ_surjective x
  change r (Q (A (s x))) = B.mkQ x
  rw [hQ, hs']

end
end ZeroSeminorm
