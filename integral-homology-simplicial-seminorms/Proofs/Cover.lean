module

public import Proofs.Kernel
public import Proofs.Profile

@[expose] public section

namespace ZeroSeminorm

noncomputable section

open Filter Topology
open scoped ContDiff

universe u v
variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C]
  {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Chain-level input from a cyclic cover. In the geometric application
`I f` integrates f(height) times the fixed closed form on straight simplices,
and `weight` integrates over the straightening of the base level. All estimates
are required only on smooth functions. -/
structure CoverData (b : T →L[ℝ] C) where
  I : (ℝ → ℝ) →ₗ[ℝ] C →ₗ[ℝ] ℝ
  weight : (ℝ → ℝ) →ₗ[ℝ] ℝ
  z : ℕ → C
  P : ℕ → T
  boundary : ∀ j, b (P j) = z (j+1) - z 0
  K : ℝ
  nonneg : 0 ≤ K
  level : ∀ j, ‖z j‖ ≤ K
  total : weight (fun _ => 1) = 1
  support : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ D : ℝ, 0 ≤ D →
    (∀ t, |t| ≤ K → |f t| ≤ D) → |weight f| ≤ K * D
  shift : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ j, I f (z j) = weight (fun t => f (j+t))
  bounded : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ D : ℝ, 0 ≤ D →
    (∀ t, |f t| ≤ D) → ∀ c, ‖I f c‖ ≤ K * D * ‖c‖
  stokes : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ D : ℝ, 0 ≤ D →
    (∀ t, ‖deriv f t‖ ≤ D) → ∀ w, ‖I f (b w)‖ ≤ K * D * ‖w‖

theorem approx {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Submodule ℝ E) (x : E) (u : ℕ → E) (a : ℕ → ℝ)
    (hu : ∀ j, x - u j ∈ B) (ha : Tendsto a atTop (𝓝 0)) (hb : ∀ j, ‖u j‖ ≤ a j) :
    x ∈ closure (B : Set E) := by
  have hn : Tendsto u atTop (𝓝 0) := squeeze_zero_norm hb ha
  have hc := (tendsto_const_nhds (x := x)).sub hn
  rw [sub_zero] at hc
  exact mem_closure_of_tendsto hc (Eventually.of_forall hu)

namespace CoverData

variable {b : T →L[ℝ] C} (d : CoverData b)

def classRep (r : Exponent) (R : ℝ) (hR : 0 < R) : Exact b :=
  ⟨((d.I (profile r R)).comp b.toLinearMap).mkContinuous (d.K * R^((r:ℝ)-1))
    (d.stokes _ (profile_smooth r hR) _ (by positivity) (profile_slope r hR)),
    ⟨d.I (profile r R),fun _ => rfl⟩⟩

theorem norm_classRep (r : Exponent) (R : ℝ) (hR : 0 < R) :
    ‖d.classRep r R hR‖ ≤ d.K * R^((r:ℝ)-1) :=
  LinearMap.mkContinuous_norm_le ((d.I (profile r R)).comp b.toLinearMap)
    (mul_nonneg d.nonneg (Real.rpow_nonneg hR.le _))
    (d.stokes _ (profile_smooth r hR) _ (by positivity) (profile_slope r hR))

theorem cutoff (r : Exponent) {R : ℝ} (hR : 1 ≤ R) :
    d.classRep r 1 zero_lt_one - d.classRep r R (zero_lt_one.trans_le hR) ∈ Boundaries b := by
  let f := profile r 1 - profile r R
  have hf : ContDiff ℝ ∞ f := (profile_smooth r zero_lt_one).sub
    (profile_smooth r (zero_lt_one.trans_le hR))
  have hl : ∀ c, ‖d.I f c‖ ≤ d.K * |1-R| * ‖c‖ :=
    d.bounded f hf _ (abs_nonneg _) (profile_difference r hR)
  refine ⟨(d.I f).mkContinuous _ hl, ?_⟩
  intro t
  change d.I (profile r 1 - profile r R) (b t) =
    d.I (profile r 1) (b t) - d.I (profile r R) (b t)
  rw [map_sub,LinearMap.sub_apply]

theorem approximable (r : Exponent) :
    d.classRep r 1 zero_lt_one ∈ closure (Boundaries b : Set (Exact b)) := by
  have hn : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := d.K)).mul
    ((tendsto_rpow_neg_atTop (sub_pos.mpr r.property.2)).comp hn)
  rw [mul_zero] at h
  let u := fun j : ℕ => d.classRep r ((j:ℝ)+1) (by positivity)
  refine approx (Boundaries b) _ u _ ?_ h ?_
  · intro j
    exact d.cutoff r (le_add_of_nonneg_left (Nat.cast_nonneg j))
  · intro j
    rw [Function.comp_apply,neg_sub]
    exact d.norm_classRep _ _ _

theorem level_estimate (r : Exponent) (j : ℕ) :
    |d.I (profile r 1) (d.z (j+1)) - ((j:ℝ)+1)^(r:ℝ)| ≤ d.K * (d.K+1) := by
  let a := ((j:ℝ)+1)^(r:ℝ)
  let f := fun t : ℝ => profile r 1 ((j:ℝ)+1+t)
  have hf : ContDiff ℝ ∞ f := (profile_smooth r zero_lt_one).comp
    (contDiff_const.add contDiff_id)
  have hg : ContDiff ℝ ∞ (f - a • fun _ : ℝ => (1:ℝ)) :=
    hf.sub (contDiff_const.smul contDiff_const)
  have hb (t : ℝ) (ht : |t| ≤ d.K) :
      |(f - a • fun _ : ℝ => (1:ℝ)) t| ≤ d.K+1 := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one]
    exact (profile_asymptotic r (le_add_of_nonneg_left (Nat.cast_nonneg j)) t).trans
      (add_le_add_left ht 1)
  have he := d.support _ hg _ (add_nonneg d.nonneg zero_le_one) hb
  rw [map_sub,map_smul,d.total,smul_eq_mul,mul_one] at he
  rw [d.shift _ (profile_smooth r zero_lt_one)]
  push_cast
  exact he

theorem asymptotic (r : Exponent) :
    Tendsto (fun j => (d.classRep r 1 zero_lt_one).val (d.P j) *
      ((j:ℝ)+1) ^ (-(r:ℝ))) atTop (𝓝 1) := by
  let x := d.classRep r 1 zero_lt_one
  let u := fun j : ℕ => x.val (d.P j) - ((j:ℝ)+1)^(r:ℝ)
  have he (j) : |u j| ≤ d.K * (d.K+1) + |d.I (profile r 1) (d.z 0)| := by
    change |d.I (profile r 1) (b (d.P j)) - ((j:ℝ)+1)^(r:ℝ)| ≤ _
    rw [d.boundary,map_sub,sub_right_comm]
    exact (abs_sub _ _).trans (add_le_add (d.level_estimate r j) le_rfl)
  have h := (bounded_decay r.property.1 he).add (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add] at h
  refine h.congr (fun j => ?_)
  dsimp only [u,x]
  rw [sub_mul,← Real.rpow_add (by positivity), add_neg_cancel,Real.rpow_zero,sub_add_cancel]

include d in
theorem continuum : Large (EH b) := by
  let L := fun j => ((ContinuousLinearMap.apply ℝ ℝ (d.P j)).comp (Exact b).subtypeL).toLinearMap
  refine large_quotient (Boundaries b) L (fun r => d.classRep r 1 zero_lt_one)
    ?_ (d.asymptotic) (d.approximable)
  rintro z ⟨f,hf⟩
  refine ⟨‖f‖ * (d.K + d.K),fun j => ?_⟩
  change |z.val (d.P j)| ≤ _
  rw [← hf,← Real.norm_eq_abs,d.boundary]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (d.level _) (d.level _))) (norm_nonneg _))

end CoverData
end
end ZeroSeminorm
