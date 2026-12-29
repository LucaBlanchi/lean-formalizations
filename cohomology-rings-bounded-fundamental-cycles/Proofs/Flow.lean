module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set Metric Filter
open scoped NNReal Topology

namespace ProductRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local fundamental solution exists around every time, using an explicit
Picard box of radius 1 in the space of operators. -/
theorem localIntegral [CompleteSpace E] {a : ℝ → E →L[ℝ] E} (ha : Continuous a)
    (t : ℝ) (u : E) :
    ∃ b c : ℝ, t ∈ Ioo b c ∧ ∃ x : ℝ → E, x t = u ∧
      ∀ s ∈ Ioo b c, HasDerivAt x (a s (x s)) s := by
  let K : ℝ≥0 := ‖a t‖₊ + 1
  let L : ℝ≥0 := K * (1 + ‖u‖₊)
  have ht : ‖a t‖ < (K : ℝ) := by simp [K]
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ha.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht))
  let r := min ε (1 / ((L : ℝ) + 1))
  have hr : 0 < r := lt_min hε (by positivity)
  have hk : ∀ s ∈ Icc (t - r) (t + r), ‖a s‖ ≤ (K : ℝ) := by
    intro s hs
    have H : s ∈ closedBall t ε := by
      rw [mem_closedBall, Real.dist_eq, abs_le]
      have he : r ≤ ε := min_le_left _ _
      constructor <;> linarith [hs.1, hs.2]
    exact le_of_lt (hb H)
  let t₀ : Icc (t - r) (t + r) := ⟨t, by constructor <;> linarith⟩
  have hp : IsPicardLindelof (fun s y => a s y) t₀ u 1 0 L K := by
    refine ⟨fun s hs => ((a s).lipschitzWith.weaken ?_).lipschitzOnWith,
      fun y _ => (ha.clm_apply continuous_const).continuousOn, ?_, ?_⟩
    · exact hk s hs
    · intro s hs y hy
      rw [mem_closedBall, dist_eq_norm] at hy
      exact ((a s).le_opNorm y).trans
        (mul_le_mul (hk s hs) ((norm_le_norm_sub_add y u).trans (add_le_add_left hy _))
          (norm_nonneg y) K.coe_nonneg)
    · change (L : ℝ) * max (t + r - t) (t - (t - r)) ≤ (↑(1 : ℝ≥0) : ℝ) - ↑(0 : ℝ≥0)
      rw [add_sub_cancel_left, sub_sub_cancel, max_self, NNReal.coe_one, NNReal.coe_zero, sub_zero]
      have h := (le_div_iff₀ (by positivity : 0 < (L : ℝ) + 1)).mp
        (show r ≤ 1 / ((L : ℝ) + 1) from min_le_right _ _)
      linarith
  obtain ⟨x, hx, dx⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨_, _, ⟨sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩, x, hx, fun s hs =>
    (dx s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩

section
variable {K V B : Type*} [RCLike K]
  [NormedAddCommGroup V] [NormedSpace K V] [NormedSpace ℝ V] [IsScalarTower ℝ K V]
  [NormedAddCommGroup B] [NormedSpace K B] [NormedSpace ℝ B] [IsScalarTower ℝ K B]

theorem evalD {t : ℝ} {a : ℝ → V →L[K] B} {x : ℝ → V}
    {a' : V →L[K] B} {x' : V} (ha : HasDerivAt a a' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => a s (x s)) (a' (x t) + a t x') t := by
  let r := ContinuousLinearMap.restrictScalarsL K V B ℝ ℝ
  exact (r.hasFDerivAt.comp_hasDerivAt t ha).clm_apply hx

theorem evalConstD {t : ℝ} {a : ℝ → V →L[K] B} {a' : V →L[K] B}
    (ha : HasDerivAt a a' t) (x : V) :
    HasDerivAt (fun s => a s x) (a' x) t := by
  simpa using evalD ha (hasDerivAt_const t x)

theorem constEvalD {t : ℝ} (a : V →L[K] B) {x : ℝ → V} {x' : V}
    (hx : HasDerivAt x x' t) : HasDerivAt (fun s => a (x s)) (a x') t := by
  simpa using evalD (hasDerivAt_const t a) hx

omit [IsScalarTower ℝ K V] in
theorem unique {h : ℝ → V →L[K] V} (hc : Continuous h) {t b c : ℝ} (ht : t ∈ Ioo b c)
    {x y : ℝ → V}
    (hx : ∀ s ∈ Ioo b c, HasDerivAt x (h s (x s)) s)
    (hy : ∀ s ∈ Ioo b c, HasDerivAt y (h s (y s)) s)
    (heq : x t = y t) : EqOn x y (Ioo b c) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (K := Icc b c) hc.nnnorm.continuousOn
  exact ODE_solution_unique_of_mem_Ioo (K := C) (v := fun s z => h s z) (s := fun _ => univ)
    (fun s hs => ((h s).lipschitzWith.weaken
      (hC ⟨s, Ioo_subset_Icc_self hs, rfl⟩)).lipschitzOnWith)
    ht (fun s hs => ⟨hx s hs, trivial⟩) (fun s hs => ⟨hy s hs, trivial⟩) heq

theorem frame [CompleteSpace V] {h : ℝ → V →L[K] V} (hc : Continuous h) (t : ℝ) :
    ∃ b c : ℝ, t ∈ Ioo b c ∧ ∃ g : ℝ → V →L[K] V,
    g t = ContinuousLinearMap.id K V ∧ (∀ᶠ s in 𝓝 t, (g s).IsInvertible) ∧
    ∀ x : V, ∀ s ∈ Ioo b c, HasDerivAt (fun r => g r x) (h s (g s x)) s := by
  let a := fun s => (ContinuousLinearMap.compL K V V V (h s)).restrictScalars ℝ
  have ha : Continuous a :=
    (ContinuousLinearMap.restrictScalarsL K _ _ ℝ ℝ).continuous.comp
      ((ContinuousLinearMap.compL K V V V).continuous.comp hc)
  obtain ⟨b, c, ht, g, hg, dg⟩ := localIntegral ha t (ContinuousLinearMap.id K V)
  refine ⟨b, c, ht, g, hg, ?_, fun x s hs => evalConstD (dg s hs) x⟩
  apply (dg t ht).continuousAt.eventually
  apply ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds
  exact ⟨ContinuousLinearEquiv.refl K V, hg.symm⟩

end
end ProductRigidity
