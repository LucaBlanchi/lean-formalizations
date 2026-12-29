module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section

namespace ProductVolume

noncomputable section

/-- Finite real chains, with the ℓ¹ norm. The algebraic dual consists of all
cochains. Completion would lose potentially unbounded primitives. -/
@[implicit_reducible] def Chain (α : Type*) := α →₀ ℝ

namespace Chain

variable {α β : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : AddCommGroup (Chain α) := inferInstanceAs (AddCommGroup (α →₀ ℝ))
instance : Module ℝ (Chain α) := inferInstanceAs (Module ℝ (α →₀ ℝ))
instance : Norm (Chain α) := ⟨fun x => Finsupp.sum x (fun _ a => ‖a‖)⟩

theorem norm_sum (x : Chain α) :
    ‖x‖ = ∑ a ∈ Finsupp.support x, ‖Finsupp.toFun x a‖ := rfl

theorem norm_core (α : Type*) : NormedSpace.Core ℝ (Chain α) where
  norm_nonneg := by intro x; rw [norm_sum]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  norm_triangle := by
    classical
    intro x y
    let s := Finsupp.support x ∪ Finsupp.support y
    have hu (z : Chain α) (hz : Finsupp.support z ⊆ s) :
        ‖z‖ = ∑ a ∈ s, ‖Finsupp.toFun z a‖ :=
      Finsupp.sum_of_support_subset z hz (fun _ a => ‖a‖) (by simp)
    rw [hu (x+y) (Finsupp.support_add (g₁ := (x : α →₀ ℝ)) (g₂ := (y : α →₀ ℝ))),
      hu x Finset.subset_union_left,hu y Finset.subset_union_right,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun a _ => ?_)
    exact norm_add_le (Finsupp.toFun x a) (Finsupp.toFun y a)
  norm_smul := by
    intro c x
    change Finsupp.sum (c • (x : α →₀ ℝ)) (fun _ a => ‖a‖) = _
    rw [Finsupp.sum_smul_index (by simp),norm_sum,Finset.mul_sum]
    simp [Finsupp.sum,norm_mul]
    rfl
  norm_eq_zero_iff := by
    intro x
    rw [norm_sum]
    constructor
    · intro h
      apply Finsupp.ext; intro a
      by_contra hn
      have hh := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => norm_nonneg (Finsupp.toFun x i))).mp h a (Finsupp.mem_support_iff.mpr hn)
      exact hn (norm_eq_zero.mp hh)
    · intro h
      simp [h]

instance : NormedAddCommGroup (Chain α) := NormedAddCommGroup.ofCore (norm_core α)
instance : NormedSpace ℝ (Chain α) := ⟨fun c x => ((norm_core α).norm_smul c x).le⟩

def basis (a : α) : Chain α := Finsupp.single a 1

@[simp] theorem norm_basis (a : α) : ‖basis a‖ = 1 := by
  change Finsupp.sum (Finsupp.single a (1:ℝ)) (fun _ x => ‖x‖) = 1
  rw [Finsupp.sum_single_index (by simp),norm_one]

theorem ext {f g : Chain α →L[ℝ] E} (h : ∀ a, f (basis a) = g (basis a)) :
    f = g := by
  apply ContinuousLinearMap.coe_injective
  apply Finsupp.lhom_ext
  intro a c
  have he : Finsupp.single a c = (c • basis a : Chain α) := by
    change Finsupp.single a c = c • Finsupp.single a (1:ℝ)
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [he]
  change f (c • basis a) = g (c • basis a)
  rw [map_smul,map_smul,h]

theorem bound {f : Chain α →ₗ[ℝ] E} {K : ℝ} (h : ∀ a, ‖f (basis a)‖ ≤ K)
    (x : Chain α) : ‖f x‖ ≤ K * ‖x‖ := by
  have he : x = ∑ a ∈ Finsupp.support x, Finsupp.toFun x a • basis a := by
    change (x : α →₀ ℝ) = ∑ a ∈ Finsupp.support x, Finsupp.toFun x a • Finsupp.single a (1:ℝ)
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single x).symm
  rw [norm_sum,Finset.mul_sum]; conv_lhs => rw [he]
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [map_smul,norm_smul,mul_comm K]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

def extend (f : α → E) (K : ℝ) (h : ∀ a, ‖f a‖ ≤ K) : Chain α →L[ℝ] E :=
  let L : Chain α →ₗ[ℝ] E := Finsupp.linearCombination ℝ f
  L.mkContinuous K (bound (fun a => by
    change ‖Finsupp.linearCombination ℝ f (Finsupp.single a 1)‖ ≤ K
    rw [Finsupp.linearCombination_single,one_smul]
    exact h a))

@[simp] theorem extend_basis (f : α → E) (K : ℝ) (h : ∀ a, ‖f a‖ ≤ K) (a : α) :
    extend f K h (basis a) = f a := by
  change Finsupp.linearCombination ℝ f (Finsupp.single a 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

end Chain
end
end ProductVolume
