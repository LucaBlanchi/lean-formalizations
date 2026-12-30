module

public import Proofs.BiasPhysical
public import Proofs.BiasContinue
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

variable {m : Option ℕ} {F : Matrix κ ι ℂ} {r : ℝ}

theorem Interior.near (h : Interior γ p t) :
    ∀ᶠ u in 𝓝 t, Interior γ p u := by
  have hc : ContinuousAt (left γ p) t := by unfold left;fun_prop
  have hd : ContinuousAt (right γ p) t := by unfold right;fun_prop
  filter_upwards [lt_mem_nhds h.pos,hc.eventually (lt_mem_nhds h.l),
    hd.eventually (lt_mem_nhds h.r)] with u h1 h2 h3
  exact ⟨h.g,h.gc,h.prob,h.q,h1,h2,h3⟩

theorem Regular.log_slope (h : Regular (gram γ F) γ p t C) (hi : Interior γ p t)
    (hf : Tight γ F) (hm : admissible (Fintype.card ι) p m) :
    HasDerivAt (logGap m F γ p) ((avg m p (response (gram γ F) γ p t)).re/t) t := by
  let G := response (gram γ F) γ p t
  have hd := realAvg_diff (m:=m) (p:=p) (pencilCost (off γ (gram γ F)) p)
    (fun b => (G b).re/t) (fun b =>
      h.pencilCost_slope hf.flat hi.pos (hi.pencil_det hf b).1)
  have he : realAvg m p (fun b => (G b).re/t) = (avg m p G).re/t := by
    simp_rw [div_eq_inv_mul]
    rw [realAvg_mul,realAvg_re]
  rw [he] at hd
  exact hd.congr_of_eventuallyEq <| hi.near.mono fun _ hu => (hu.center hm hf).symm

theorem Box.log_slope (h : Box a γ p t) (hf : Tight γ F)
    (hm : admissible (Fintype.card ι) p m) (hr : 0 < r) (hr' : r ≤ 1) :
    HasDerivAt (fun s => logGap m F γ p (s*t))
      ((signalBias m (gram γ F) γ p t r).re/r) r := by
  have hu := h.terminal hf.flat (real_tube h.positive ⟨hr.le,hr'⟩)
  rw [mul_comm,←Complex.ofReal_mul] at hu
  have ht := h.pos
  convert! (hu.log_slope (h.path hr hr') hf hm).comp (h:=fun s => s*t) r
    ((hasDerivAt_id' r).mul_const t) using 1
  rw [signalBias,mul_comm (t:ℂ),Complex.ofReal_mul]
  field_simp

theorem Box.err_link [Nonempty ι] (h : Box a γ p t) (hf : Tight γ F)
    (hm : admissible (Fintype.card ι) p m) :
    (signalBias m (gram γ F) γ p t 1).re = elasticity γ p t * errGap m F γ p t := by
  have hu := h.terminal hf.flat (real_tube h.positive ⟨zero_le_one,le_rfl⟩)
  rw [Complex.ofReal_one,mul_one] at hu
  have he := (hu.log_slope h.toInterior hf hm).unique (h.gap_slope hm F)
  rw [signalBias,mul_one]
  exact (div_left_inj' h.pos.ne').mp he

theorem gap_zero (m : Option ℕ) (F : Matrix κ ι ℂ) (γ p : ℝ) :
    logGap m F γ p 0 = 0 := by
  cases m <;> simp [logGap,lawAlong,success,snr,logLaw,logPower,realAvg,ave,E]

theorem gap_cont_zero (m : Option ℕ) (F : Matrix κ ι ℂ) (γ p : ℝ) :
    ContinuousAt (logGap m F γ p) 0 := by
  have hd := realAvg_diff (m:=m) (p:=p) (fun u b => logPower F b u)
    (fun b => gain F b 0) (fun b => power_deriv F b _ le_rfl)
  have hs : ContinuousAt (snr γ p) 0 := by
    unfold snr left right;fun_prop (disch := simp)
  have hc : ContinuousAt (lawAlong γ p) 0 := by
    unfold lawAlong logLaw success;fun_prop (disch := simp)
  refine (hc.const_mul _).sub (ContinuousAt.comp (f:=snr γ p) (g:=fun u => realAvg m p (fun b => logPower F b u)) ?_ hs)
  rw [show snr γ p 0 = 0 by simp [snr]]
  exact hd.continuousAt


end Bias

end ManovaMoments
