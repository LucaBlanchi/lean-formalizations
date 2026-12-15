module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Tactic.Module
public import Matrices.BinaryLatticeLimit
public import Matrices.SectionContinuity

@[expose] public section

namespace Matrices
open Submodule Filter
open scoped Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def localRotation (u v : E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ u)ᗮ.reflection.trans (ℝ ∙ ((-u)-v))ᗮ.reflection

theorem localRotation_apply {u v : E} (h : ‖u‖ = ‖v‖) : localRotation u v u = v := by
  have hh : ‖-u‖ = ‖v‖ := by rwa [norm_neg]
  simp only [localRotation,LinearIsometryEquiv.trans_apply,reflection_orthogonalComplement_singleton_eq_neg,
    reflection_sub hh]

theorem localRotation_fix {u v x : E} (hu : inner ℝ u x = 0) (hv : inner ℝ v x = 0) :
    localRotation u v x = x := by
  have h : x ∈ (ℝ ∙ u)ᗮ := mem_orthogonal_singleton_iff_inner_right.mpr hu
  have h' : x ∈ (ℝ ∙ ((-u)-v))ᗮ :=
    mem_orthogonal_singleton_iff_inner_right.mpr (by rw [inner_sub_left,inner_neg_left,hu,hv]; simp)
  simp only [localRotation,LinearIsometryEquiv.trans_apply,reflection_mem_subspace_eq_self h,
    reflection_mem_subspace_eq_self h']

theorem localRotation_self (u x : E) : localRotation u u x = x := by
  have hh : (ℝ ∙ ((-u)-u)) = ℝ ∙ u := by
    rw [show -u-u = (-2:ℝ) • u by module,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (-2:ℝ) ≠ 0))]
  simp [localRotation,hh]

theorem localRotation_tendsto {α : Type*} {L : Filter α} {x y z : α → E} {u w : E}
    (hu : u ≠ 0) (hx : Tendsto x L (𝓝 u)) (hy : Tendsto y L (𝓝 u))
    (hz : Tendsto z L (𝓝 w)) :
    Tendsto (fun i => localRotation (x i) (y i) (z i)) L (𝓝 w) := by
  have hh : -u-u ≠ 0 := by
    rw [show -u-u = (-2:ℝ) • u by module]
    exact smul_ne_zero (by norm_num) hu
  suffices Tendsto (fun i => localRotation (x i) (y i) (z i)) L (𝓝 (localRotation u u w)) by
    rwa [localRotation_self] at this
  have hr {p q : α → E} {a b : E} (ha : a ≠ 0) (hp : Tendsto p L (𝓝 a))
      (hq : Tendsto q L (𝓝 b)) :
      Tendsto (fun i => (ℝ ∙ p i)ᗮ.reflection (q i)) L (𝓝 ((ℝ ∙ a)ᗮ.reflection b)) := by
    simp only [reflection_orthogonal_apply,reflection_singleton_apply]
    exact ((((hp.inner hq).div (hp.norm.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))).smul hp).const_smul
      (2:ℕ) |>.sub hq).neg
  exact hr hh (hx.neg.sub hy) (hr hu hx hz)

theorem isometry_pair {x y u v : E}
    (hx : ‖x‖ = ‖u‖) (hy : ‖y‖ = ‖v‖) (hxy : inner ℝ x y = 0) (huv : inner ℝ u v = 0) :
    ∃ e : E ≃ₗᵢ[ℝ] E, e x = u ∧ e y = v := by
  let e := localRotation x u
  have he : e x = u := localRotation_apply hx
  refine ⟨e.trans (localRotation (e y) v),?_,?_⟩
  · rw [LinearIsometryEquiv.trans_apply,he]
    apply localRotation_fix
    · rw [← he,real_inner_comm,e.inner_map_map,hxy]
    · rwa [real_inner_comm]
  · rw [LinearIsometryEquiv.trans_apply]
    exact localRotation_apply ((e.norm_map y).trans hy)

end
end Matrices

namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real Filter
open scoped Topology
noncomputable section

abbrev RealVector (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Rotation (n : ℕ) := RealVector n ≃ₗᵢ[ℝ] RealVector n
variable {n : ℕ}

def rotationMatrix (e : Rotation n) : Matrix (Fin n) (Fin n) ℝ :=
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  b.toBasis.toMatrix (b.map e).toBasis

theorem rotationMatrix_orthogonal (e : Rotation n) :
    (rotationMatrix e)ᵀ * rotationMatrix e = 1 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  exact (mem_orthogonalGroup_iff' _ ℝ).mp (b.toMatrix_orthonormalBasis_mem_orthogonal (b.map e))

theorem rotationMatrix_apply (e : Rotation n) (i j : Fin n) :
    rotationMatrix e i j = e (EuclideanSpace.basisFun (Fin n) ℝ j) i := by
  simp [rotationMatrix,Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply]

theorem sectionSpan_rotation (l : Fin n → Fin 2) (e : Rotation n) :
    sectionSpan l (rotationMatrix e) = span ℝ ((fun i => e (EuclideanSpace.basisFun (Fin n) ℝ i)) ''
      {i | l i = 0}) := by
  unfold sectionSpan
  have he (i) : WithLp.toLp 2 ((rotationMatrix e).col i) = e (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    ext j; exact rotationMatrix_apply _ _ _
  simp only [he]

theorem rotation_tendsto {α : Type*} {L : Filter α} {e : α → Rotation n} {f : Rotation n}
    (h : ∀ x, Tendsto (fun i => e i x) L (𝓝 (f x))) :
    Tendsto (fun i => rotationMatrix (e i)) L (𝓝 (rotationMatrix f)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [rotationMatrix_apply]
  exact ((PiLp.continuous_apply 2 _ i).tendsto _).comp (h _)

theorem sectionVolume_tendsto_line {α : Type*} {L : Filter α} [L.IsCountablyGenerated]
    {l : Fin n → Fin 2} {i : Fin n} (hl : {j | l j = 0} = {i})
    (b : Body) {u : RealVector n} {x : α → RealVector n} (hu : ‖u‖ = 1)
    (hx : ∀ᶠ j in L, ‖x j‖ = 1) (ht : Tendsto x L (𝓝 u)) :
    Tendsto (fun j => sectionVolume l b (ℝ ∙ x j)) L (𝓝 (sectionVolume l b (ℝ ∙ u))) := by
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  let e := localRotation (d i) u
  have he : e (d i) = u := localRotation_apply ((d.orthonormal.1 i).trans hu.symm)
  let f := fun j => e.trans (localRotation u (x j))
  have hf (z) : Tendsto (fun j => f j z) L (𝓝 (e z)) := by
    simp only [f,LinearIsometryEquiv.trans_apply]
    exact localRotation_tendsto (u := u) (x := fun _ => u) (z := fun _ => e z) (w := e z) (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) tendsto_const_nhds ht tendsto_const_nhds
  have hh := sectionVolume_tendsto l b (rotationMatrix_orthogonal e)
    (Eventually.of_forall (fun j => rotationMatrix_orthogonal (f j))) (rotation_tendsto hf)
  rw [sectionSpan_rotation,hl,Set.image_singleton,show e (EuclideanSpace.basisFun (Fin n) ℝ i) = u from he] at hh
  apply hh.congr'
  filter_upwards [hx] with j hj
  rw [sectionSpan_rotation,hl,Set.image_singleton]
  change sectionVolume l b (ℝ ∙ localRotation u (x j) (e (d i))) = _
  rw [he,localRotation_apply (hu.trans hj.symm)]

end
end Matrices

namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real Filter
open scoped Topology
noncomputable section

variable {n : ℕ}

theorem moving_pair {α : Type*} {L : Filter α} {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} {x y : α → E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0)
    (hx : ∀ᶠ j in L, ‖x j‖ = 1) (hy : ∀ᶠ j in L, ‖y j‖ = 1)
    (hxy : ∀ᶠ j in L, inner ℝ (x j) (y j) = 0)
    (ht : Tendsto x L (𝓝 u)) (hs : Tendsto y L (𝓝 v)) :
    ∃ f : α → E ≃ₗᵢ[ℝ] E, (∀ z, Tendsto (fun j => f j z) L (𝓝 z)) ∧
      ∀ᶠ j in L, f j u = x j ∧ f j v = y j := by
  let e := fun j => localRotation u (x j)
  let f := fun j => (e j).trans (localRotation (e j v) (y j))
  have he (z) : Tendsto (fun j => e j z) L (𝓝 z) :=
    localRotation_tendsto (u := u) (x := fun _ => u) (z := fun _ => z) (w := z) (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) tendsto_const_nhds ht tendsto_const_nhds
  refine ⟨f,?_,?_⟩
  · intro z
    simp only [f,LinearIsometryEquiv.trans_apply]
    exact localRotation_tendsto (u := v) (x := fun j => e j v) (z := fun j => e j z) (w := z)
      (norm_ne_zero_iff.mp (by rw [hv]; norm_num)) (he v) hs (he z)
  filter_upwards [hx,hy,hxy] with j hj hj' hjo
  have he' : e j u = x j := localRotation_apply (hu.trans hj.symm)
  refine ⟨?_,?_⟩
  · unfold f
    rw [LinearIsometryEquiv.trans_apply,he']
    apply localRotation_fix
    · rw [← he',real_inner_comm,(e j).inner_map_map,ho]
    · rwa [real_inner_comm]
  · unfold f
    rw [LinearIsometryEquiv.trans_apply]
    exact localRotation_apply (((e j).norm_map v).trans (hv.trans hj'.symm))

theorem sectionVolume_tendsto_pair {α : Type*} {L : Filter α} [L.IsCountablyGenerated]
    {l : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j) (hl : {k | l k = 0} = {i,j})
    (b : Body) {u v : RealVector n} {x y : α → RealVector n}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0)
    (hx : ∀ᶠ k in L, ‖x k‖ = 1) (hy : ∀ᶠ k in L, ‖y k‖ = 1)
    (hxy : ∀ᶠ k in L, inner ℝ (x k) (y k) = 0)
    (ht : Tendsto x L (𝓝 u)) (hs : Tendsto y L (𝓝 v)) :
    Tendsto (fun k => sectionVolume l b (span ℝ {x k,y k})) L
      (𝓝 (sectionVolume l b (span ℝ {u,v}))) := by
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨e,he,he'⟩ := isometry_pair ((d.orthonormal.1 i).trans hu.symm)
    ((d.orthonormal.1 j).trans hv.symm) (d.orthonormal.2 hij) ho
  obtain ⟨f,hf,hf'⟩ := moving_pair hu hv ho hx hy hxy ht hs
  have hh := sectionVolume_tendsto l b (rotationMatrix_orthogonal e)
    (Eventually.of_forall (fun k => rotationMatrix_orthogonal (e.trans (f k))))
    (rotation_tendsto (fun z => hf (e z)))
  rw [sectionSpan_rotation,hl,Set.image_insert_eq,Set.image_singleton] at hh
  change Tendsto _ _ (𝓝 (sectionVolume l b (span ℝ {e (d i),e (d j)}))) at hh
  rw [he,he'] at hh
  apply hh.congr'
  filter_upwards [hf'] with k hk
  rw [sectionSpan_rotation,hl,Set.image_insert_eq,Set.image_singleton]
  change sectionVolume l b (span ℝ {f k (e (d i)), f k (e (d j))}) = _
  rw [he,he',hk.1,hk.2]

end
end Matrices

namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real Filter NormedSpace
open scoped Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def pairResidual (p : E × E) := p.2 - inner ℝ (normalize p.1) p.2 • normalize p.1

theorem pairResidual_span (p : E × E) :
    span ℝ ({normalize p.1,normalize (pairResidual p)} : Set E) = span ℝ {p.1,p.2} := by
  apply le_antisymm
  · rw [span_le]
    have hu : normalize p.1 ∈ span ℝ ({p.1,p.2} : Set E) := smul_mem _ _ (subset_span (by simp))
    exact Set.insert_subset hu (Set.singleton_subset_iff.mpr (smul_mem _ _
      (sub_mem (subset_span (by simp)) (smul_mem _ _ hu))))
  · rw [span_le]
    let P := span ℝ ({normalize p.1,normalize (pairResidual p)} : Set E)
    have hu : normalize p.1 ∈ P := subset_span (by simp)
    have hv : normalize (pairResidual p) ∈ P := subset_span (by simp)
    have hu' := smul_mem P ‖p.1‖ hu
    have hv' := smul_mem P ‖pairResidual p‖ hv
    rw [norm_smul_normalize] at hu' hv'
    refine Set.insert_subset hu' (Set.singleton_subset_iff.mpr ?_)
    change p.2 ∈ P
    rw [pairResidual] at hv'
    exact (sub_mem_iff_left P (smul_mem _ _ hu)).mp hv'

theorem pairResidual_ne {p : E × E} (hp : 0 < binaryArea p.1 p.2) :
    p.1 ≠ 0 ∧ pairResidual p ≠ 0 := by
  have hn : p.1 ≠ 0 := by intro h; simp [binaryArea,h] at hp
  refine ⟨hn,?_⟩
  intro h
  have hh : ∃ t : ℝ, p.2 = t • p.1 :=
    ⟨inner ℝ (normalize p.1) p.2 * ‖p.1‖⁻¹, by rw [mul_smul]; exact sub_eq_zero.mp h⟩
  obtain ⟨t,ht⟩ := hh
  rw [ht,binaryArea,norm_smul,Real.norm_eq_abs,real_inner_smul_right,real_inner_self_eq_norm_sq,
    mul_pow,sq_abs,show ‖p.1‖^2 * (t^2*‖p.1‖^2) - (t*‖p.1‖^2)^2 = 0 by ring,sqrt_zero] at hp
  exact lt_irrefl _ hp

theorem pairResidual_orth {p : E × E} (hp : p.1 ≠ 0) :
    inner ℝ (normalize p.1) (normalize (pairResidual p)) = 0 := by
  rw [show normalize (pairResidual p) = ‖pairResidual p‖⁻¹ • pairResidual p from rfl,real_inner_smul_right,
    pairResidual,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_normalize_eq_one_iff.mpr hp]
  simp

variable {n : ℕ}

theorem continuousAt_planeVolume {l : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j)
    (hl : {k | l k = 0} = {i,j}) (b : Body)
    (p : PlanePair n) (hp : 0 < binaryArea p.1 p.2) :
    ContinuousAt (pairWeight (sectionVolume l b)) p := by
  obtain ⟨hu,hv⟩ := pairResidual_ne hp
  have hx : ContinuousAt (fun q : PlanePair n => normalize q.1) p :=
    (continuous_fst.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hu)).smul continuous_fst.continuousAt
  have hr : ContinuousAt pairResidual p :=
    continuous_snd.continuousAt.sub ((hx.inner (𝕜 := ℝ) continuous_snd.continuousAt).smul hx)
  have hy : ContinuousAt (fun q : PlanePair n => normalize (pairResidual q)) p :=
    (hr.norm.inv₀ (norm_ne_zero_iff.mpr hv)).smul hr
  have h₁ := continuous_fst.continuousAt.eventually_ne hu
  have h₂ := hr.eventually_ne hv
  have hh := sectionVolume_tendsto_pair hij hl b (norm_normalize_eq_one_iff.mpr hu)
    (norm_normalize_eq_one_iff.mpr hv) (pairResidual_orth hu)
    (h₁.mono fun _ h => norm_normalize_eq_one_iff.mpr h)
    (h₂.mono fun _ h => norm_normalize_eq_one_iff.mpr h)
    (h₁.mono fun _ h => pairResidual_orth h) hx.tendsto hy.tendsto
  simp only [pairResidual_span] at hh
  exact hh

end
end Matrices
