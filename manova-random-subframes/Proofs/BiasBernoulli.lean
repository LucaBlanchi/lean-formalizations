module

public import Proofs.BiasDynamics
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

def allowance (a : ℝ) := Real.exp (growth (ceiling a)/a)*(a⁻¹*2)^4

def response (P : Mat ι) (γ p : ℝ) (u : ℂ) (b : Bits ι) :=
  -trace (core P γ p u b * mask p b)

theorem Box.cost_bound (h : Box a γ p t) (hf : Flat γ P) (hz : z ∈ tube a) :
    E p (fun b => cost (core P γ p (t*z) b)) ≤ allowance a * energy (off γ P) := by
  let T (s : ℝ) := core P γ s (track p t s*z)
  let f (s : ℝ) (b : Bits ι) := cost (T s b)
  let g (s : ℝ) (b : Bits ι) := diffCost (T s b) (speed (T s b) s b)
  have he := gronwall_mask h.prob h.q (growth_pos (ceiling a)) f g
    (fun _ _ _ => cost_nonneg _) (fun s hs b =>
      cost_deriv (core_deriv (hs.2.trans_lt h.q) (h.regular hf hs hz) b))
    (fun s hs b => (h.regular hf hs hz).generator (hs.2.trans_lt h.q) b)
  have hh : f 0 (fun _ => false) = ‖(track p t 0:ℂ)*z‖^4 * energy (off γ P) := by
    unfold f T
    rw [(h.regular hf ⟨le_rfl,h.prob.le⟩ hz).core_initial hf]
    simp [cost,diagEnergy,energy,off_diag hf,mul_pow,Finset.mul_sum]
  have h0 := h.positive
  have hp := sub_pos.mpr h.q
  have h1 : growth (ceiling a)/(1-p)*p ≤ growth (ceiling a)/a :=
    (mul_le_of_le_one_right (div_nonneg (growth_pos _) hp.le) h.q.le).trans
      (div_le_div_of_nonneg_left (growth_pos _) h0 h.qc)
  have h2 : ‖(track p t 0:ℂ)*z‖ ≤ a⁻¹*2 := by
    obtain ⟨ht,ht',_⟩ := h.range ⟨le_rfl,h.prob.le⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_mul (ht'.trans h.tle) (tube_norm h.positive h.le hz).2
      (norm_nonneg _) (by positivity)
  rw [hh,←mul_assoc] at he
  unfold f T at he
  rw [track_end h.q] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (Real.exp_le_exp.mpr h1) (pow_le_pow_left₀ (norm_nonneg _) h2 4)
      (by positivity) (by positivity)) (energy_nonneg _))

theorem Regular.component (h : Regular P γ p z C) (hp : Density p) (i : ι) :
    ‖mean p (fun b => bit p (b i)*core P γ p z b i i)‖ ≤
      E p (fun b => ‖core P γ p z b i i‖^2) := by
  let f := fun b => core P γ p z b i i
  rw [ibp,←mean_mul,←E_smooth p i (fun b => ‖core P γ p z b i i‖^2)]
  refine (norm_mean hp _).trans (E_mono hp fun b => ?_)
  have hg := h.change_left (update b i false) i i i true
  simp only [update_idem,show sign (update b i false) i true = 1 by simp [sign,bit],neg_mul,one_mul] at hg
  rw [jump,hg,norm_mul,norm_mul,norm_neg,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp.1,
    abs_of_nonneg (sub_nonneg.mpr hp.2)]
  let x := ‖f (update b i true)‖
  let y := ‖f (update b i false)‖
  have hh : x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]
  have he : p*(1-p) ≤ p := mul_le_of_le_one_right hp.1 (by linarith [hp.1])
  have hu : p*(1-p) ≤ 1-p := mul_le_of_le_one_left (sub_nonneg.mpr hp.2) hp.2
  refine (mul_le_mul_of_nonneg_left hh hp.q).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hu (sq_nonneg _))

theorem Box.independent (h : Box a γ p t) (hf : Flat γ P) (hz : z ∈ tube a) :
    ‖mean p (response P γ p (t*z))‖ ≤ allowance a * energy (off γ P) := by
  have hp : Density p := ⟨h.prob.le,h.q.le⟩
  let T := core P γ p (t*z)
  have he : mean p (response P γ p (t*z)) =
      -(∑ i, mean p (fun b => bit p (b i)*T b i i)) := by
    rw [←mean_sum]
    simp only [mean,response,trace,Matrix.diag_apply,mask,Matrix.mul_diagonal,mul_neg,sum_neg_distrib,T]
    simp only [mul_comm]
  rw [he,norm_neg]
  refine (norm_sum_le ..).trans ?_
  refine (sum_le_sum (s:=univ) (fun i _ => (h.terminal hf hz).component hp i)).trans ?_
  rw [←E_sum]
  exact (E_mono hp (g:=fun b => cost (T b))
    (fun b => le_add_of_nonneg_right (energy_nonneg (T b)))).trans (h.cost_bound hf hz)

end Bias

end ManovaMoments
