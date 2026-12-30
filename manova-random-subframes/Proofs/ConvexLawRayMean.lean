module

public import Proofs.ConvexLawEnvelope
public import Proofs.ConvexLawFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z H : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

variable [Nonempty ι] [Nonempty κ] {m : Option ℕ} {e : ℝ} (hv : Valid (Fintype.card ι) p m)
include hv

theorem Valid.slope_bound (V : Matrix κ ι ℂ) (hV : V*Vᴴ=1) (hg : 0 < γ) (hg' : γ < 1)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι) (hr : 0 < ρ)
    (d : κ → ℝ) (hd : ∑ i, d i = 0) (hd' : ∀ i, |d i| ≤ K) (ht : |t| * K ≤ 1) :
    ρ*t*response p m γ V d (fun x => kernel ρ x^2) ≤
      p*(ρ*upperRate γ p ρ * defect γ V) + 2*offset ρ (Fintype.card ι) + (ρ*t)^2*K^2 := by
  obtain ⟨e,hb,-⟩ := benchmark_exists hg hv.hp hv.hq hr
  have ht' (i : κ) : 0 ≤ γ⁻¹ + t*d i := by
    have hh := (mul_le_mul_of_nonneg_left (hd' i) (abs_nonneg t)).trans ht
    rw [←abs_mul,abs_le] at hh
    linarith [(one_le_inv₀ hg).mpr hg'.le,hh.1]
  obtain ⟨F,he,hf⟩ := ray V hV hg hγ d hd ht'
  have hl := hv.lower F he hg hγ hr hb
  have hu := hv.upperBase V hV hg hg' hγ hr hb
  have hh (b : Bits ι) : sampleTest F (kernel ρ) b ≤
      sampleTest (base γ V) (kernel ρ) b - ρ*t*score γ V d (fun x => kernel ρ x^2) b +
      (ρ*t)^2*(Fintype.card ι * K^2) := by
    rw [sample_kernel F b hr.le,sample_kernel _ b hr.le]
    exact quadratic (subgram_psd _ b) (subgram_psd F b) hr.le (hf b) (direction_norm hV b _ hd')
  have hh' := hv.mono (X:=fun b => sampleTest F (kernel ρ) b) hh
  rw [mean_add,mean_sub,mean_mul,hv.const,←obs,←obs,←response] at hh'
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  rw [show (ρ*t)^2*(Fintype.card ι * K^2)/Fintype.card ι = (ρ*t)^2*K^2 by field_simp] at hh'
  linarith only [hh',hl,hu]

theorem Valid.compare (V F : Matrix κ ι ℂ) (hV : V*Vᴴ=1) (hg : 0 < γ) (hm : γ⁻¹ ≤ M)
    (u : κ → ℝ) (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = Fintype.card ι)
    (hf : Fᴴ*F = sandwich V u) (hL : 0 < L)
    (hh : Support f h M ε K) :
    obs p m (base γ V) f - response p m γ V (drift L γ u (Fintype.card ι)) h ≤
      obs p m F f + ε + ((M+2)*K+1)/L := by
  have ht := hv.mono (sample_compare hV hg hm u hu hs hf hL hh)
  rw [mean_sub,mean_add,mean_add,hv.const,hv.const,←obs,←obs,←response] at ht
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  rw [mul_div_cancel_left₀ _ hn.ne',show ((M+2)*K+1) * ((Fintype.card ι:ℝ)/L) /
    Fintype.card ι = ((M+2)*K+1)/L by field_simp] at ht
  exact ht

end ConvexLaw

end ManovaMoments
