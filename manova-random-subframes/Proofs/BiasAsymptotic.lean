module

public import Proofs.BiasScenario
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

def Bound (f : Scenario a → ℂ) := ∃ C : ℝ, ∀ᶠ u in limit a, ‖f u‖ ≤ C
def Near (f g : Scenario a → ℂ) := Tendsto (fun u => f u - g u) (limit a) (𝓝 0)

variable {f g h k : Scenario a → ℂ}

theorem Bound.of_le (C : ℝ) (h : ∀ u, ‖f u‖ ≤ C) : Bound f :=
  ⟨C,Eventually.of_forall h⟩

theorem Bound.const (z : ℂ) : Bound (fun _ : Scenario a => z) := Bound.of_le ‖z‖ (fun _ => le_rfl)

theorem Bound.add (hf : Bound f) (hg : Bound g) : Bound (fun u => f u + g u) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with u hu hv
  exact (norm_add_le ..).trans (add_le_add hu hv)

theorem Bound.mul (hf : Bound f) (hg : Bound g) : Bound (fun u => f u * g u) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C*D,?_⟩
  filter_upwards [hC,hD] with u hu hv
  exact (norm_mul_le ..).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem Bound.pow (hf : Bound f) (j : ℕ) : Bound (fun u => f u ^ j) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C^j,?_⟩
  filter_upwards [hC] with u hu
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hu j

theorem Bound.of_limit (hf : Tendsto f (limit a) (𝓝 z)) : Bound f :=
  ⟨‖z‖+1,(hf.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hz => le_of_lt hz⟩

theorem Bound.zero (hf : Bound f) (hg : Tendsto g (limit a) (𝓝 0)) :
    Tendsto (fun u => f u*g u) (limit a) (𝓝 0) := isBoundedUnder_le_mul_tendsto_zero hf hg

theorem Near.refl (f : Scenario a → ℂ) : Near f f := by simp [Near,tendsto_const_nhds]

theorem Near.of_eq (he : ∀ u, f u = g u) : Near f g := by rw [funext he];exact Near.refl _

theorem Near.zero : Near f (fun _ => 0) ↔ Tendsto f (limit a) (𝓝 0) := by simp [Near]

theorem Near.symm (he : Near f g) : Near g f := by
  unfold Near at *
  simpa only [neg_zero,neg_sub] using he.neg

theorem Near.trans (he : Near f g) (hh : Near g h) : Near f h := by
  unfold Near at *
  simpa only [add_zero,sub_add_sub_cancel] using he.add hh

theorem Near.add (he : Near f g) (hh : Near h k) :
    Near (fun u => f u + h u) (fun u => g u + k u) := by
  unfold Near at *
  convert! he.add hh using 1
  · funext u;ring
  · rw [add_zero]

theorem Near.mul_left (he : Near f g) (hh : Bound h) :
    Near (fun u => h u * f u) (fun u => h u * g u) := by
  unfold Near at *
  simp_rw [←mul_sub]
  exact hh.zero he

theorem Near.mul_right (he : Near f g) (hh : Bound h) :
    Near (fun u => f u * h u) (fun u => g u * h u) := by
  simp_rw [mul_comm _ (h _)]
  exact he.mul_left hh

theorem Near.sum {J : Type} (S : Finset J) (F G : J → Scenario a → ℂ)
    (he : ∀ j ∈ S, Near (F j) (G j)) :
    Near (fun u => ∑ j ∈ S, F j u) (fun u => ∑ j ∈ S, G j u) := by
  unfold Near at *
  simp_rw [←sum_sub_distrib]
  simpa using tendsto_finsetSum S he


end Bias

end ManovaMoments
