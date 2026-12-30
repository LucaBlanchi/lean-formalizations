module
public import Proofs.Raj.Sample
public import Proofs.Raj.Haar

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

variable {μ : Measure Torus} [IsProbabilityMeasure μ] {N : ℕ} {e : ℝ}

lemma tails (f : Torus → ℝ) (hf : Continuous f) (hf' : ∀ x, |f x| ≤ 1) (hN : 0 < N)
    (he : 0 < e) :
    (iid μ N).real {s | e*N ≤ |(∑ i, f (s i)) - N*(∫ x, f x ∂μ)|} ≤
      2 * Real.exp (-(e^2/2)*N) := by
  let bad (f : Torus → ℝ) : Set (Fin N → Torus) :=
    {s | e*N ≤ (∑ i, f (s i)) - N*(∫ x, f x ∂μ)}
  have n := conc (μ:=μ) (fun x => -f x) hf.neg (fun x => by simpa using hf' x) hN he
  rw [two_mul]
  apply le_trans _ (add_le_add (conc (μ:=μ) f hf hf' hN he) n)
  apply le_trans _ (measureReal_union_le (bad f) (bad fun x => -f x))
  refine measureReal_mono ?_
  intro s
  simp only [bad, Set.mem_ofPred, Set.mem_union, integral_neg, sum_neg_distrib,mul_neg]
  grind

lemma dev (n : ℤ) (hN : 0 < N) (he : 0 < e) :
    (iid μ N).real {s | ‖coeff μ n‖ + 2*e < ‖emp s n‖} ≤
      4 * Real.exp (-(e^2/2)*N) := by
  let a := fun x : Torus => (fourier n x).re
  let b := fun x : Torus => (fourier n x).im
  have ha := tails (μ:=μ) a (by unfold a; fun_prop)
    (fun x => (Complex.abs_re_le_norm _).trans (normF n x).le) hN he
  have hb := tails (μ:=μ) b (by unfold b; fun_prop)
    (fun x => (Complex.abs_im_le_norm _).trans (normF n x).le) hN he
  rw [show (4:ℝ)=2+2 by norm_num,add_mul]
  apply le_trans _ (add_le_add ha hb)
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro s h
  change ‖coeff μ n‖ + 2*e < ‖emp s n‖ at h
  let z := ∑ i, fourier n (s i)
  let d := z - (N:ℂ)*coeff μ n
  have hpos : (0:ℝ)<N := by positivity
  have hl : 2*e*N < ‖d‖ := by
    have est := norm_sub_norm_le z ((N:ℂ)*coeff μ n)
    rw [norm_mul,Complex.norm_natCast] at est
    rw [emp,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_eq_div,lt_div_iff₀ hpos] at h
    change _ < ‖z-(N:ℂ)*coeff μ n‖
    unfold z at *
    nlinarith
  have hm := hl.trans_le (Complex.norm_le_abs_re_add_abs_im d)
  have ar : (∫ x, a x ∂μ) = (coeff μ n).re := integral_re (intF μ n)
  have br : (∫ x, b x ∂μ) = (coeff μ n).im := integral_im (intF μ n)
  have da : z.re = ∑ i, a (s i) := map_sum Complex.reCLM _ _
  have db : z.im = ∑ i, b (s i) := map_sum Complex.imCLM _ _
  simp only [Set.mem_union,Set.mem_ofPred,ar,br]
  simp only [d,Complex.sub_re,Complex.sub_im,da,db,Complex.mul_re,Complex.mul_im,
    Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,add_zero] at hm
  by_contra! hne
  linarith

end SpectralMultiplicity.Raj
