module

public import AiMath.QuantumSOSClosed
public import AiMath.QuantumSOSDual
public import Mathlib.Analysis.Convex.Cone.Dual

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

 theorem isSOS_zero (V : Submodule ℝ (ι → ℝ)) : isSOS V 0 := by
  refine ⟨0,fun _ => 0,fun _ => V.zero_mem,?_⟩
  simp

 theorem isSOS_add (V : Submodule ℝ (ι → ℝ)) {p r : ι → ℝ}
    (hp : isSOS V p) (hr : isSOS V r) : isSOS V (p+r) := by
  obtain ⟨m,v,hv,hp⟩ := hp
  obtain ⟨n,w,hw,hr⟩ := hr
  have h := isSOS_of_finite_family V (Sum.elim v w) (by
    intro j
    cases j with
    | inl j => exact hv j
    | inr j => exact hw j)
  have he : (fun i => ∑ j : Fin m ⊕ Fin n, (Sum.elim v w j i)^2)=p+r := by
    funext i
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.add_apply]
    rw [← hp i,← hr i]
  rwa [he] at h

 theorem isSOS_smul (V : Submodule ℝ (ι → ℝ)) {p : ι → ℝ}
    (hp : isSOS V p) (c : ℝ) (hc : 0 ≤ c) : isSOS V (c • p) := by
  obtain ⟨m,v,hv,hp⟩ := hp
  refine ⟨m,fun j => Real.sqrt c • v j,
    fun j => V.smul_mem _ (hv j),?_⟩
  intro i
  change c*p i=∑ j, (Real.sqrt c*v j i)^2
  simp only [mul_pow,Real.sq_sqrt hc,← Finset.mul_sum]
  rw [hp i]

/-- The actual closed cone, ready for Hahn–Banach separation. -/
noncomputable def sosProperCone (P : Matrix ι ι ℝ)
    (hPt : P.transpose=P) (hP : P*P=P) : ProperCone ℝ (ι → ℝ) where
  carrier := {p | isSOS (LinearMap.range P.mulVecLin) p}
  zero_mem' := isSOS_zero _
  add_mem' := fun hp hr => isSOS_add _ hp hr
  smul_mem' := fun c p hp => isSOS_smul _ hp c.1 c.2
  isClosed' := isSOS_range_isClosed P hPt hP

/-- Every continuous linear functional on a finite coordinate space is the
literal dot pairing with its coordinate values. -/
theorem functional_eq_pairing (f : (ι → ℝ) →L[ℝ] ℝ) (p : ι → ℝ) :
    f p=pairing (fun i => f (Pi.single i 1)) p := by
  have he : p=∑ i, p i • Pi.single i 1 := by
    ext i
    simp [Pi.single_apply]
  calc
    f p=f (∑ i, p i • Pi.single i 1) := congrArg f he
    _ = ∑ i, p i*f (Pi.single i 1) := by simp
    _ = pairing (fun i => f (Pi.single i 1)) p := by
      unfold pairing
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Bipolar characterization of the actual SOS cone, obtained from its
proved closedness and Hahn–Banach, not assumed as a cone property. -/
theorem isSOS_range_iff_dualInequalities (P : Matrix ι ι ℝ)
    (hPt : P.transpose=P) (hP : P*P=P) (p : ι → ℝ) :
    isSOS (LinearMap.range P.mulVecLin) p ↔
    dualInequalities {l | ∀ r, isSOS (LinearMap.range P.mulVecLin) r →
      0 ≤ pairing l r} p := by
  constructor
  · intro hp l hl
    exact hl p hp
  · intro hp
    by_contra hnot
    have hx : p ∉ sosProperCone P hPt hP := hnot
    obtain ⟨f,hf,hfp⟩ := (sosProperCone P hPt hP).hyperplane_separation_point hx
    let l : ι → ℝ := fun i => f (Pi.single i 1)
    have hl : ∀ r, isSOS (LinearMap.range P.mulVecLin) r → 0 ≤ pairing l r := by
      intro r hr
      rw [← functional_eq_pairing f r]
      exact hf r hr
    have hnon := hp l hl
    rw [← functional_eq_pairing f p] at hnon
    linarith

#print axioms isSOS_range_iff_dualInequalities
end AiMath.Quantum
