module
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice

@[expose] public section
noncomputable section
namespace Cheeger
open Finset
variable {G : Type} [Group G]

open Classical

def inside (s : G) (F : Finset G) : ℝ := (F.filter fun g => s*g ∈ F).card

def ratio (t a : G) (F : Finset G) :=
  1 - (inside t F + inside a F) / (2 * F.card)

def HasRatio (t a : G) (c : ℝ) :=
  IsGLB {x | ∃ F : Finset G, F.Nonempty ∧ ratio t a F = x} c

def Marked (t a : G) :=
  t ≠ 1 ∧ a ≠ 1 ∧ t ≠ t⁻¹ ∧ a ≠ a⁻¹ ∧ t ≠ a ∧ t ≠ a⁻¹ ∧
  Subgroup.closure ({t,a} : Set G) = ⊤

def prefixSum (t : G) (f : G → ℝ) (g : G) (n : ℕ) :=
  ∑ j ∈ range n, f (t^j * g)

def buffer (t : G) (f : G → ℝ) (θ : ℝ) (g : G) :=
  ⨆ n : ℕ, prefixSum t f g n - n * θ

theorem buffer_bounds {t : G} {f : G → ℝ} {θ : ℝ}
    (h : ∀ g n, prefixSum t f g n ≤ n * θ + 1) (g : G) :
    0 ≤ buffer t f θ g ∧ buffer t f θ g ≤ 1 ∧
    f g ≤ θ + buffer t f θ g - buffer t f θ (t*g) := by
  have b (n : ℕ) : prefixSum t f g n - n * θ ≤ buffer t f θ g :=
    le_ciSup (show BddAbove (Set.range fun k : ℕ => prefixSum t f g k - k * θ)
      from ⟨1,by rintro _ ⟨k,rfl⟩; linarith [h g k]⟩) n
  refine ⟨by simpa [prefixSum] using b 0,ciSup_le fun n => by linarith [h g n],?_⟩
  rw [le_sub_comm]
  apply ciSup_le
  intro n
  have e : prefixSum t f g (n+1) = f g + prefixSum t f (t*g) n := by
    simp [prefixSum,sum_range_succ',pow_succ,mul_assoc,add_comm]
  have e' := b (n+1)
  rw [e,Nat.cast_succ] at e'
  linarith

theorem push_sum (s : G) (F : Finset G) (u : G → ℝ) (hu : ∀ g, 0 ≤ u g) :
    (∑ g ∈ F.filter (fun g => s*g ∈ F), u (s*g)) ≤ ∑ g ∈ F, u g := by
  rw [← sum_image (f := u) (g := fun g => s*g) (by intro a _ b _ e; exact mul_left_cancel e)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hg).2
  exact fun g _ _ => hu g

theorem count_edges (a : G) (F : Finset G) (u v : G → ℝ)
    (hu : ∀ g, 0 ≤ u g) (hv : ∀ g, 0 ≤ v g) (h : ∀ g, 1 ≤ u g + v (a*g)) :
    inside a F ≤ ∑ g ∈ F, (u g + v g) := by
  rw [sum_add_distrib]
  let S := F.filter fun g => a*g ∈ F
  calc
    _ = ∑ _ ∈ S, (1:ℝ) := by simp [S,inside]
    _ ≤ ∑ g ∈ S, (u g + v (a*g)) := sum_le_sum fun g _ => h g
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g _ _ => hu g)
        (push_sum a F v hv)

end Cheeger
