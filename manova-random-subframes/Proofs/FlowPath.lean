module

public import Proofs.FlowGenerator
public import Proofs.FlowReverse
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

def time (p : ℝ) (z : ℂ) (s : ℝ) := (track p 1 s:ℂ)*z

theorem time_norm (hq : p < 1) (hs : s ≤ p) : ‖time p z s‖ ≤ ‖z‖ := by
  have hh := sub_pos.mpr hq
  have hu := sub_pos.mpr (hs.trans_lt hq)
  rw [time,norm_mul,Complex.norm_real,Real.norm_eq_abs,track,one_mul,
    abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hu).mpr (by linarith))

theorem time_end (hq : p < 1) (z : ℂ) : time p z p = z := by
  rw [time,track_end hq,Complex.ofReal_one,one_mul]

theorem derivative (hs : s < 1) (h : Good P γ s (time p z s) C) (b : Bits ι) :
    HasDerivAt (fun x => M P γ x (time p z x) b)
      (speed (M P γ s (time p z s) b) s (time p z s) b) s := by
  have hu := inv_deriv (fun x => kernel P γ x (time p z x) b) _
    (kernel_deriv P γ p 1 z hs b) (h.unit b)
  convert hu.const_smul (scale γ:ℂ) using 1
  · rfl
  simp only [speed,M,time,Bias.scalar,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_neg,Matrix.neg_mul,
    neg_smul,neg_neg]
  module

def packet (P : Mat ι) (γ p : ℝ) (z : ℂ) (s : ℝ) (b : Bits ι) :=
  Bias.cost (M P γ s (time p z s) b)

def derivativeCost (P : Mat ι) (γ p : ℝ) (z : ℂ) (s : ℝ) (b : Bits ι) :=
  let v := time p z s
  diffCost (M P γ s v b) (speed (M P γ s v b) s v b)

def factor (C p : ℝ) := Real.exp (totalRate C/(1-p)*p)

theorem factor_one (hp : 0 ≤ p) (hq : p < 1) (C : ℝ) : 1 ≤ factor C p := by
  rw [factor,Real.one_le_exp_iff]
  exact mul_nonneg (div_nonneg (rate_nonneg _) (sub_pos.mpr hq).le) hp

theorem packet_growth (hp : 0 < p) (hq : p < 1)
    (h : ∀ s ∈ Set.Icc (0:ℝ) p, Good P γ s (time p z s) C) :
    let a := packet P γ p z 0 (fun _ => false)
    let b := E p (fun b => Bias.cost (M P γ p z b))
    b ≤ factor C p*a ∧ a ≤ factor C p*b := by
  let f := packet P γ p z
  let g := derivativeCost P γ p z
  have hf (s) (_ : s ∈ Set.Icc (0:ℝ) p) (b : Bits ι) : 0 ≤ f s b := cost_nonneg _
  have hd (s) (hs : s ∈ Set.Icc (0:ℝ) p) (b : Bits ι) :
      HasDerivAt (fun x => f x b) (g s b) s :=
    cost_deriv (derivative (hs.2.trans_lt hq) (h s hs) b)
  have he (s) (hs : s ∈ Set.Icc (0:ℝ) p) (b : Bits ι) :
      -(totalRate C*f s b) ≤ (1-s)*g s b + updates (f s) b ∧
        (1-s)*g s b + updates (f s) b ≤ totalRate C*f s b :=
    abs_le.mp ((h s hs).generator (hs.2.trans_lt hq) b)
  have h1 := gronwall_mask hp hq (rate_nonneg C) f g hf hd (fun s hs b => (he s hs b).2)
  have h2 := gronwall_reverse hp hq (rate_nonneg C) f g hf hd
    (fun s hs b => by rw [neg_mul];exact (he s hs b).1)
  have hh : f p = fun b => Bias.cost (M P γ p z b) := by
    funext b;unfold f packet;rw [time_end hq]
  rw [hh] at h1 h2
  exact ⟨h1,h2⟩


end Flow

end ManovaMoments
