module

public import Proofs.TailChord
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

theorem tail_reduction (hh : 0 < h) (hh' : h ≤ 1) (hb : 0 < b) (hhb : h*b < 1)
    (hc : ∫ t, centred h b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (F : Matrix κ ι ℂ) (he : rt (Fᴴ * F) = Fintype.card ι)
    {R : ℝ≥0} (hr : 1 ≤ R) (hp : p=b*tilt h b R/R) (hp' : Density p)
    (hc' : Continuous (tailLoss h b R)) (hi' : Integrable (tailLoss h b R) μ) :
    E p (fun v => Real.log (normalDet h b F (twoPower 0 R v))) ≤
      (∫ x, Real.log (normalDet h b F x) ∂Measure.pi (fun _ : ι => μ))+
      2*Fintype.card ι*(∫ x, tailLoss h b R x ∂μ) := by
  let L (i) := 1+val F 1 F i
  let ψ := tailLoss h b R
  let N (x) := Real.log (normalDet h b F x)
  let G (x : ι → ℝ≥0) := N x + ∑ j, L j*ψ (x j)
  let ν := Measure.pi (fun _ : ι => μ)
  have hcG : Continuous G := by
    refine (normal_log_cont hh hhb F).add ?_
    exact continuous_finsetSum univ fun i _ => continuous_const.mul (hc'.comp (continuous_apply i))
  have hiψ (j : ι) : Integrable (fun x : ι → ℝ≥0 => ψ (x j)) ν :=
    (measurePreserving_eval (fun _ : ι => μ) j).integrable_comp_of_integrable hi'
  have hiG (s) (w) : Integrable (fun x => G (resample s x w)) ν := by
    refine (mixed_integrable hh hh' hb hhb hc hi F s w).add
      (integrable_finsetSum univ (f:=fun i x => L i*ψ (resample s x w i)) ?_)
    intro i _
    by_cases hmem : i∈s
    · simp [resample,hmem];exact integrable_const _
    simp only [resample,hmem,ite_false]
    exact (hiψ i).const_mul _
  have hr0 := zero_lt_one.trans_le hr
  have hψ0 : ψ 0=0 := tail_low hh hhb hr0 (by positivity)
  have hψr : ψ R=0 := tail_low hh hhb hr0 le_rfl
  have hs (i : ι) (w : ι → ℝ≥0) :
      0 ≤ ∫ x, G (update w i x) - (p*G (update w i R)+(1-p)*G (update w i 0)) ∂μ := by
    let H (x) := G (update w i x) - (p*G (update w i R)+(1-p)*G (update w i 0))
    by_cases hhH : Integrable H μ
    · let c := (1-h*b)*tilt h b R/R
      let v := c*(N (update w i R)-N (update w i 0))
      have ht : (∫ x, centred h b x*v ∂μ) = 0 := by rw [integral_mul_const,hc,zero_mul]
      apply le_trans ht.ge (integral_mono ((centred_integrable hh hhb).mul_const v) hhH ?_)
      intro x
      have hR : (0:ℝ) < R := hr0
      have htx := tilt_pos hh hhb x
      have heq : endpoint h b R x=p+centred h b x*c := by
        unfold endpoint c;rw [hp,centred];field_simp;unfold tilt;ring
      have hu (t) : G (update w i t) =
          N (update w i t)+ (L i*ψ t+∑ j ∈ univ.erase i, L j*ψ (w j)) := by
        unfold G
        rw [←add_sum_erase _ _ (mem_univ i),update_self]
        congr 2
        exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
      have hv := tail_chord hh hh' hhb hr F i w x
      change endpoint h b R x * N (update w i R) + (1-endpoint h b R x)*N (update w i 0) ≤
        N (update w i x) + L i*ψ x at hv
      rw [heq] at hv
      unfold H v
      rw [hu,hu,hu,hψ0,hψr]
      linarith only [hv]
    exact (integral_undef hhH).ge
  have h := tensor_mean hp' hcG hiG hs
  have h0 (v : Bits ι) : G (twoPower 0 R v)=N (twoPower 0 R v) := by
    have hu (j : ι) : ψ (twoPower 0 R v j)=0 := by
      cases ht : v j <;> simp [twoPower,ht,hψr,hψ0]
    simp [G,hu]
  simp_rw [h0] at h
  refine h.trans_eq ?_
  have hiN : Integrable N ν := by
    have hu (x : ι → ℝ≥0) : resample ∅ x 0 = x := by ext;simp [resample]
    simpa [hu,N,ν] using mixed_integrable hh hh' hb hhb hc hi F ∅ 0
  have hv (j : ι) (_ : j∈univ) : Integrable (fun x : ι → ℝ≥0 => L j*ψ (x j)) ν :=
    (hiψ j).const_mul _
  have heψ (j : ι) : (∫ x : ι → ℝ≥0, L j*ψ (x j) ∂ν) = L j*∫ x, ψ x ∂μ := by
    rw [integral_const_mul,integral_comp_eval (μ:=fun _ : ι => μ) (i:=j) hi'.aestronglyMeasurable]
  have hL : ∑ i, L i=2*Fintype.card ι := by
    simp only [L,sum_add_distrib,←rt_val,Matrix.mul_one,he,sum_const,card_univ,nsmul_eq_mul];ring
  unfold G
  rw [integral_add hiN (integrable_finsetSum univ hv),integral_finsetSum univ hv]
  change _ + (∑ j, ∫ x : ι → ℝ≥0, L j*ψ (x j) ∂ν) = _
  simp_rw [heψ]
  rw [←sum_mul,hL]
end ManovaMoments
