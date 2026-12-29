module
public import Proofs.Density
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Cheeger
open Finset
variable {G : Type} [Group G]

theorem lower_estimate (t a : G) (θ : ℝ) (u v : G → ℝ)
    (hu : ∀ g, 0 ≤ u g) (hv : ∀ g, 0 ≤ v g) (ha : ∀ g, 1 ≤ u g + v (a*g))
    (h : ∀ g n, prefixSum t (fun w => u w + v w) g n ≤ n * θ + 1)
    (F : Finset G) (hf : F.Nonempty) : (1-θ)/2 ≤ ratio t a F := by
  let ψ := buffer t (fun w => u w + v w) θ
  have b (g : G) := buffer_bounds h g
  have hd := count_edges t F (fun g => ψ (t*g)) (fun g => 1 - ψ g)
    (fun g => (b _).1) (fun g => sub_nonneg.mpr (b _).2.1) (fun g => by linarith)
  have he := count_edges a F u v hu hv ha
  have hh : inside t F + inside a F ≤ F.card * (1 + θ) := by
    refine (add_le_add hd he).trans ?_
    rw [← sum_add_distrib,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro g _
    have hg : u g + v g ≤ θ + ψ g - ψ (t*g) := (b g).2.2
    linarith
  have pos : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hf
  unfold ratio
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith

end Cheeger
