module

public import Proofs.BiasDet
public import Proofs.BiasAverages
public import Proofs.BiasSpeed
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

variable {m : Option ℕ} {F : Matrix κ ι ℂ}

def capStat (m : Option ℕ) (p : ℝ) (F : Matrix κ ι ℂ) (ρ : ℝ) :=
  realAvg m p (fun b => logPower F b ρ) / (Fintype.card ι * p)
def errStat (m : Option ℕ) (p : ℝ) (F : Matrix κ ι ℂ) (ρ : ℝ) :=
  let B := ((Real.sqrt ρ:ℝ):ℂ) • F
  realAvg m p (fun b => rt (mask 0 b * (normal (B*mask 0 b))⁻¹)) / (Fintype.card ι * p)

def logGap (m : Option ℕ) (F : Matrix κ ι ℂ) (γ p t : ℝ) :=
  Fintype.card ι * p * lawAlong γ p t - realAvg m p (fun b => logPower F b (snr γ p t))

def errGap (m : Option ℕ) (F : Matrix κ ι ℂ) (γ p t : ℝ) :=
  Fintype.card ι * p * (errStat m p F (snr γ p t) - (1-success γ p t))

variable [Nonempty ι]

theorem logGap_eq (hp : 0 < p) (m : Option ℕ) (F : Matrix κ ι ℂ) (γ t : ℝ) :
    logGap m F γ p t = Fintype.card ι*p*(logLaw γ p (success γ p t) - capStat m p F (snr γ p t)) := by
  rw [logGap,lawAlong,capStat,mul_sub,mul_div_cancel₀ _ (by positivity : Fintype.card ι*p ≠ 0)]

omit [Nonempty ι] in
theorem Interior.center (h : Interior γ p t) (hm : admissible (Fintype.card ι) p m)
    (hf : Tight γ F) :
    realAvg m p (pencilCost (off γ (gram γ F)) p t) = logGap m F γ p t := by
  have he : pencilCost (off γ (gram γ F)) p t = fun b =>
      (-1:ℝ)*(logPower F b (snr γ p t) +
        Fintype.card κ * Real.log (left γ p t/c γ p t) +
        Fintype.card ι * Real.log (c γ p t) +
        (Real.log (right γ p t)-Real.log (c γ p t))*pop b) := by
    funext b; rw [(h.pencil_det hf b).2];ring
  rw [he,realAvg_mul,realAvg_add,realAvg_add,realAvg_add,realAvg_mul _ (@pop ι _),realAvg_const hm h.q.le,
    realAvg_const hm h.q.le,realAvg_pop hm h.q.le,logGap,lawAlong,mul_assoc _ p,h.law_expression,
    hf.aspect_real]
  ring

theorem gain_stat (F : Matrix κ ι ℂ) (hm : admissible (Fintype.card ι) p m)
    (hp : 0 < p) (hq : p ≤ 1) (hr : 0 ≤ ρ) :
    ρ * realAvg m p (fun b => gain F b ρ) = Fintype.card ι*p*(1-errStat m p F ρ) := by
  unfold errStat
  dsimp only
  rw [mul_sub,mul_one,mul_div_cancel₀ _ (by positivity : Fintype.card ι*p ≠ 0)]
  simp_rw [trace_selected,rt_pop,←gain_formula F _ ρ hr]
  rw [realAvg_sub,realAvg_pop hm hq,realAvg_mul,sub_sub_cancel]

theorem Interior.gap_slope (h : Interior γ p t) (hm : admissible (Fintype.card ι) p m)
    (F : Matrix κ ι ℂ) :
    HasDerivAt (logGap m F γ p) (elasticity γ p t * errGap m F γ p t / t) t := by
  have hd := realAvg_diff (m:=m) (p:=p) (fun u b => logPower F b u)
    (fun b => gain F b (snr γ p t)) (fun b => power_deriv F b _ h.rate.le)
  convert! (h.law_slope.const_mul (Fintype.card ι*p)).fun_sub (hd.comp t h.snr_slope) using 1
  unfold errGap
  have he := gain_stat F hm h.prob h.q.le h.rate.le
  have ht := h.pos
  field_simp
  linear_combination (elasticity γ p t)*he


end Bias

end ManovaMoments
