module

public import Proofs.BiasLogBias
public import Proofs.BiasLink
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

variable {m : Option ℕ} {F : Matrix κ ι ℂ} {Q : Mat ι} {r x ε : ℝ} [Nonempty ι]

theorem Phases.along (h : Phases Q) (m : Option ℕ)
    (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (hr' : r ≤ 1) :
    HasDerivAt (fun s => logBias m Q (s^2*x)) ((h.model m x r).re/r) r := by
  have ht := mul_pos (pow_pos hr 2) hx
  have hu : r^2*x < 1 := (mul_le_of_le_one_left hx.le (pow_le_one₀ hr.le hr')).trans_lt hx'
  convert! ((h.derivative m ht hu).comp (h:=fun s => s^2*x) r
    (((hasDerivAt_id' r).pow 2).mul_const x)) using 1
  rw [Phases.model,←Complex.ofReal_pow,←Complex.ofReal_mul,h.identity m ht hu,Complex.ofReal_re,
    (h.derivative m ht hu).deriv]
  norm_num;field_simp

theorem estimate (h : Box a γ p t) (hf : Tight γ F)
    (hm : admissible (Fintype.card ι) p m) (hq : Phases Q)
    (hb : ∀ r ∈ Set.Icc (0:ℝ) 1,
      ‖signalBias m (gram γ F) γ p t r - hq.model m (weight γ p t) r‖ ≤ ε*r) :
    |logGap m F γ p t - logBias m Q (weight γ p t)| ≤ ε ∧
    |errGap m F γ p t - 2*weight γ p t / elasticity γ p t * deriv (logBias m Q) (weight γ p t)| ≤ ε := by
  let x := weight γ p t
  let f (s : ℝ) := logGap m F γ p (s*t) - logBias m Q (s^2*x)
  let d (s : ℝ) := (signalBias m (gram γ F) γ p t s - hq.model m x s).re/s
  have hd (s : ℝ) (hs : s ∈ Set.Ioc (0:ℝ) 1) : HasDerivAt f (d s) s := by
    unfold d
    rw [Complex.sub_re,sub_div]
    exact (h.log_slope hf hm hs.1 hs.2).fun_sub (hq.along m h.w h.x hs.1 hs.2)
  have hc : ContinuousOn f (Set.Icc (0:ℝ) 1) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl|hs'
    · apply ContinuousAt.continuousWithinAt
      have hh : ContinuousAt (logGap m F γ p) (0*t) := by
        rw [zero_mul];exact gap_cont_zero ..
      have hg : ContinuousAt (logBias m Q) (0^2*x) := by
        rw [zero_pow (by decide : (2:ℕ)≠0),zero_mul];exact log_cont_zero ..
      exact (hh.comp (f:=fun s => s*t) (by fun_prop)).sub
        (hg.comp (f:=fun s => s^2*x) (by fun_prop))
    exact (hd s ⟨hs',hs.2⟩).continuousAt.continuousWithinAt
  have hh (s : ℝ) (hs : s ∈ Set.Ioc (0:ℝ) 1) : |d s| ≤ ε := by
    unfold d
    rw [abs_div,abs_of_pos hs.1,div_le_iff₀ hs.1]
    exact (Complex.abs_re_le_norm _).trans (hb s ⟨hs.1.le,hs.2⟩)
  constructor
  · obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one hc
      (fun s hs => hd s ⟨hs.1,hs.2.le⟩)
    have hu := hh s ⟨hs.1,hs.2.le⟩
    rw [he] at hu
    simpa [f,x,log_zero,gap_zero] using hu
  have hs := hh 1 ⟨zero_lt_one,le_rfl⟩
  have hv := h.elasticity_ge
  have hg := zero_lt_one.trans_le hv
  unfold d at hs
  unfold x at hs
  rw [Complex.ofReal_one,div_one,Complex.sub_re,h.err_link hf hm,Phases.model,one_pow,one_mul,
    hq.identity m h.w h.x,Complex.ofReal_re] at hs
  have hi := mul_le_mul_of_nonneg_right hv (abs_nonneg _ : 0 ≤ |errGap m F γ p t - 2*weight γ p t / elasticity γ p t * deriv (logBias m Q) (weight γ p t)|)
  rw [one_mul] at hi
  refine hi.trans ?_
  rw [show elasticity γ p t = |elasticity γ p t| from (abs_of_pos hg).symm,←abs_mul,abs_of_pos hg,mul_sub,←mul_assoc (elasticity γ p t) (_ / _),mul_div_cancel₀ _ hg.ne']
  exact hs


end Bias

end ManovaMoments
