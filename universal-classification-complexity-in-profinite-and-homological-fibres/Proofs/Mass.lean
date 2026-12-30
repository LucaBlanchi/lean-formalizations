module

public import Proofs.ChainsDual
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Cone.Extension

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
def mass {G : Type} (z : C G ℝ) := ∑ x ∈ z.support, |z x|

def Isometry {G D : Type} [Group G] [Group D] (p : G →* D) :=
  ∀ n : ℕ, ∀ z : C G ℝ, Closed n z → ∀ c : ℝ,
    (∀ y : C G ℝ, c ≤ mass (z + bd ℝ (n+1) y)) ↔
    (∀ y : C D ℝ, c ≤ mass (push ℝ p z + bd ℝ (n+1) y))

open Finsupp
variable {G : Type}

lemma mass_nonneg (z : C G ℝ) : 0 ≤ mass z := Finset.sum_nonneg fun _ _ => abs_nonneg _
lemma mass_zero : mass (0:C G ℝ) = 0 := by simp [mass]
lemma mass_neg (z : C G ℝ) : mass (-z) = mass z := by simp [mass]
lemma mass_single (l : List G) : mass (single l 1) = 1 := by simp [mass]
lemma mass_support (z : C G ℝ) {s : Finset (List G)} (hs : z.support ⊆ s) :
    mass z = ∑ x ∈ s, |z x| := by
  apply Finset.sum_subset hs
  intro x _ hx; simp [notMem_support_iff.mp hx]
lemma mass_add (x y : C G ℝ) : mass (x+y) ≤ mass x + mass y := by
  rw [mass_support _ support_add,mass_support x Finset.subset_union_left,
    mass_support y Finset.subset_union_right,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_add_le _ _
lemma mass_hom (c : ℝ) (hc : 0 < c) (x : C G ℝ) : mass (c • x) = c * mass x := by
  rw [mass_support _ support_smul,mass,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [abs_mul,abs_of_pos hc]

lemma eval_estimate (f : Raw G ℝ) (hf : ∀ l, |f l| ≤ 1) (z : C G ℝ) :
    |eval ℝ f z| ≤ mass z := by
  simp only [eval,linearCombination_apply,Finsupp.sum,smul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro l _; rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

end Chains
end ProfiniteFibres.Ordinary
