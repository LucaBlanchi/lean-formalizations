module

public import Proofs.PaleyStats
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ} {Q : Mat ι}
variable {α : Type} {L : Filter α} {l : α → ℕ} {r : α → ℝ}
variable {w : ∀ l, Sample l}

theorem predicted (hw : ∀ l, supplied (w l)) (e f : Bool)
    (hl : Tendsto l L atTop) (hr : Tendsto r L (𝓝 ρ)) (hρ : 0<ρ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun i => estimator (w (l i)) e f (r i) s) L (𝓝 (coefficient e f ρ s)) := by
  have hn := n_limit hl
  have hx : Tendsto (fun i => X (r i)) L (𝓝 (X ρ)) := (X_cont hρ).tendsto.comp hr
  have hh := X_range hρ
  have h1 := (shrink_limit hn hx).eventually (lt_mem_nhds zero_lt_one)
  have h2 := ((D_cont s).continuousAt.tendsto.comp (amplify_limit hn hx)).eventually
    (lt_mem_nhds (D_pos hs.1 (Set.Ioo_subset_Icc_self hh)))
  cases e
  · apply (finite_limit (mode f) hs.1 hn hx hh).congr'
    filter_upwards [h1,h2,hx.eventually (lt_mem_nhds hh.1)] with i hi hd hu
    exact (log_formula (hw _) hs (le_of_lt hu) hi hd _).symm
  apply (((factor_cont hρ).tendsto.comp hr).mul (finite_slope_limit (mode f) hs.1 hn hx hh)).congr'
  filter_upwards [h1,h2,hx.eventually (Ioo_mem_nhds hh.1 hh.2)] with i hi hd hu
  exact congrArg (multiplier (r i)*·) (slope_formula (hw _) hs hu hi hd _).symm

theorem actual (hw : ∀ l, supplied (w l)) (e f : Bool)
    (hl : Tendsto l L atTop) (hr : Tendsto r L (𝓝 ρ)) (hρ : 0<ρ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun i => statistic (w (l i)) e f (r i) s) L (𝓝 (coefficient e f ρ s)) := by
  have he : Tendsto (fun i => statistic (w (l i)) e f (r i) s -
      estimator (w (l i)) e f (r i) s) L (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    let δ := min (ρ/2) (1/2)
    have hd : 0<δ := lt_min (half_pos hρ) (by norm_num)
    obtain ⟨N,hN⟩ := refine_estimate hd (min_le_right _ _) (ρ+1) _ (half_pos hε)
    have h1 := (n_limit hl).eventually (eventually_ge_atTop (N:ℝ))
    have h2 := hr.eventually (Icc_mem_nhds
      ((min_le_left _ _).trans_lt (half_lt_self hρ) : δ<ρ) (lt_add_one _))
    filter_upwards [h1,h2] with i hi h
    rw [Real.dist_eq,sub_zero]
    have hn : N ≤ orderAt (l i) := by exact_mod_cast (show (N:ℝ) ≤ orderAt (l i) from hi)
    exact (hN _ _ hn _ h s hs e f).trans_lt (half_lt_self hε)
  simpa only [zero_add,sub_add_cancel] using he.add (predicted hw e f hl hr hρ hs)


end Paley

end ManovaMoments
