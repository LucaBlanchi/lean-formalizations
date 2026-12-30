module

public import Proofs.FlowPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Flow
open Filter Topology Bias
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P A : Mat ι} {γ p s C K R a : ℝ} {e u z t : ℂ} {b : Bits ι}

theorem updates_linear (f g : Bits ι → ℝ) (r : ℝ) (b : Bits ι) :
    updates (fun c => f c + r*g c) b = updates f b + r*updates g b := by
  rw [updates,updates,updates,Finset.mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def fine (C p : ℝ) (z : ℂ) := pulse C*‖z‖^2/(1-p)

theorem fine_nonneg (C : ℝ) (hq : p < 1) (z : ℂ) : 0 ≤ fine C p z := by
  have := sub_pos.mpr hq
  unfold fine pulse;positivity

theorem fine_bound (hq : p < 1) (hs : s ≤ p) (C : ℝ) (z : ℂ) :
    pulse C * ‖time p z s‖^2 ≤ (1-s) * fine C p z := by
  have hh : 0 ≤ pulse C := by unfold pulse; positivity
  calc
    _ ≤ pulse C * ‖z‖^2 := by gcongr; exact time_norm hq hs
    _ = (1-p)*fine C p z := (mul_div_cancel₀ _ (sub_pos.mpr hq).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (fine_nonneg C hq z)

theorem sharp (hp : 0 < p) (hq : p < 1)
    (h : ∀ s ∈ Set.Icc (0:ℝ) p, Good P γ s (time p z s) C) :
    let A := M P γ 0 (time p z 0) (fun _ => false)
    E p (fun b => diagEnergy (M P γ p z b)) ≤
      factor C p*(diagEnergy A + (p*fine C p z)*Bias.cost A) := by
  let T (s) := M P γ s (time p z s)
  let V (s) (b) := speed (T s b) s (time p z s) b
  let a := fine C p z
  let r (s : ℝ) := (p-s)*a
  let f (s) (b) := diagEnergy (T s b) + r s*Bias.cost (T s b)
  let g (s) (b) := diagDiff (T s b) (V s b) +
    ((-1*a)*Bias.cost (T s b) + r s * diffCost (T s b) (V s b))
  have hr (s) (hs : s ≤ p) : 0 ≤ r s :=
    mul_nonneg (sub_nonneg.mpr hs) (fine_nonneg _ hq _)
  have hf (s) (hs : s ∈ Set.Icc (0:ℝ) p) (b) : 0 ≤ f s b :=
    add_nonneg (diag_nonneg _) (mul_nonneg (hr s hs.2) (cost_nonneg _))
  have hd (s) (hs : s ∈ Set.Icc (0:ℝ) p) (b) :
      HasDerivAt (fun x => f x b) (g s b) s := by
    have hu := derivative (hs.2.trans_lt hq) (h s hs) b
    exact (diag_deriv hu).add ((((hasDerivAt_id' s).const_sub p).mul_const a).mul (cost_deriv hu))
  have hg (s) (hs : s ∈ Set.Icc (0:ℝ) p) (b) :
      (1-s)*g s b + updates (f s) b ≤ totalRate C * f s b := by
    have hu := (h s hs).diagonal (hs.2.trans_lt hq) b
    have hv := (abs_le.mp ((h s hs).generator (hs.2.trans_lt hq) b)).2
    have ht := mul_le_mul_of_nonneg_right (fine_bound hq hs.2 C z) (cost_nonneg (T s b))
    unfold g f
    rw [updates_linear (fun c => diagEnergy (T s c)) (fun c => Bias.cost (T s c)) (r s)]
    have hh := mul_le_mul_of_nonneg_left hv (hr s hs.2)
    unfold V T a at *
    linarith only [hu,hh,ht]
  have he := gronwall_mask hp hq (rate_nonneg C) f g hf hd hg
  have hh : f p = fun b => diagEnergy (M P γ p z b) := by
    funext b; simp [f,r,T,time_end hq]
  rw [hh] at he
  simpa only [factor,f,r,T,sub_zero,a] using he


end Flow

end ManovaMoments
