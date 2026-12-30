module

public import Proofs.PowerAttain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

open MeasureTheory
open scoped NNReal
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s γ δ : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

theorem harmonic_rates {R : ℝ} (hd : 0 < δ) (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m n : ℕ) [NeZero n], 0 < m → m < n →
    (m:ℝ)/n ∈ Set.Icc δ (1-δ) →
    ∃ T ⊆ positiveBand n, T.card = m/2 ∧ ∃ e : Fin m ≃ harmonics m T,
    let F := harmonicFrame m n T e
    Tight ((m:ℝ)/n) F ∧ (∀ i j, (F i j).im = 0) ∧ subframeLoss ((m:ℝ)/n) F ≤ 21400 ∧
    ∀ p ρ y : ℝ, p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R → Benchmark ((m:ℝ)/n) p ρ y →
      n*mmseGap p ρ y F ≤ A ∧ n*capGap ((m:ℝ)/n) p ρ y F ≤ A := by
  obtain ⟨C,K,hc,hk,hu,hl⟩ := controls hd R
  refine ⟨R*C*21400,by positivity,?_⟩
  intro m n _ hm hmn hg
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨T,ht,hcard,e,hf,hr,hd'⟩ := harmonic_choice hm hmn
  refine ⟨T,ht,hcard,e,hf,hr,hd',?_⟩
  intro p ρ y hp hρ hb
  let F := harmonicFrame m n T e
  have he := unit_rt F hf.2
  have H := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ R*C)
  have he1 := (rigid_gap F hd hg hp hρ hc hk hl hu hf.aspect_real he hf.pos hb).2.trans H
  have he2 := (upper_cap F hd hg hp hρ hc hu hf.aspect_real he hf.pos hb).trans H
  simpa only [Fintype.card_fin] using And.intro he1 he2

theorem harmonic_power_rates (hd : 0 < δ) (hm : 0 < μ {x | 0 < x}) (ε : ℝ)
    (ok : 0 < ε ∨ ε=0 ∧ ∃ A, ∀ᵐ x ∂μ, x ≤ A) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m n : ℕ) [NeZero n], 0 < m → m < n →
    (m:ℝ)/n ∈ Set.Icc δ (1-δ) →
    ∃ T ⊆ positiveBand n, T.card = m/2 ∧ ∃ e : Fin m ≃ harmonics m T,
    let F := harmonicFrame m n T e
    let γ := (m:ℝ)/n
    Tight γ F ∧ (∀ i j, (F i j).im = 0) ∧ subframeLoss γ F ≤ 21400 ∧
    ∀ b : ℝ≥0, 0 < b → (∫ t, centred (γ/(γ+b)) b t ∂μ = 0) →
      powerError μ γ F - (1-γ/(γ+b)*b) ∈ Set.Icc 0 (Real.sqrt (A/n)+ε) ∧
      (Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ →
       powerLaw μ γ b-powerCapacity μ F ∈ Set.Icc 0 (A/n+ε)) := by
  obtain ⟨K,hK,hl⟩ := power_error_control hd hm ε ok
  have he : 0 ≤ ε := ok.elim le_of_lt (fun h => h.1.ge)
  obtain ⟨C,hC,hu⟩ : ∃ C : ℝ, 0 < C ∧ (Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ →
      ∀ (γ : ℝ) (b : ℝ≥0), γ ∈ Set.Icc δ (1-δ) → 0 < b →
      (∫ t, centred (γ/(γ+b)) b t ∂μ = 0) →
      ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
        [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ), Tight γ F →
        powerLaw μ γ b-powerCapacity μ F ≤ C*(subframeLoss γ F/Fintype.card ι)+ε) := by
    by_cases hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ
    · obtain ⟨C,hC,hu⟩ := UniformPower.upper hd hm hi ε he (ok.imp_right And.right)
      refine ⟨C,hC,?_⟩
      intro _ g b hg hb hc I J _ _ _ _ _ _ F hf
      exact hu g b hg hb hc I J F hf.pos hf.aspect_real (unit_rt F hf.2)
    exact ⟨1,zero_lt_one,fun h => (hi h).elim⟩
  refine ⟨max C K*21400,by positivity,?_⟩
  intro m n _ hm hmn hg
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨T,ht,hcard,e,hf,hr,hd'⟩ := harmonic_choice hm hmn
  refine ⟨T,ht,hcard,e,hf,hr,hd',?_⟩
  let F := harmonicFrame m n T e
  let γ := (m:ℝ)/n
  intro b hb hc
  have hg1 := hd.trans_le hg.1
  have hg2 := hg.2.trans_lt (show 1-δ < 1 by linarith)
  have hbound {k : ℝ} (hk : 0 < k) (hle : k ≤ max C K) :
      k * (subframeLoss γ F / Fintype.card (Fin n)) ≤ max C K * 21400 / n := by
    rw [Fintype.card_fin,←mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hd' hk.le).trans (mul_le_mul_of_nonneg_right hle (by norm_num))) (by positivity)
  refine ⟨⟨sub_nonneg.mpr (iid_mmse hg1 hg2 hb rfl hc F hf.aspect_real (hf.cov hg1)),?_⟩,?_⟩
  · exact (hl γ b hg hb hc _ _ F hf).trans
      (add_le_add (Real.sqrt_le_sqrt (hbound hK (le_max_right ..))) le_rfl)
  intro hi
  refine ⟨?_,(hu hi γ b hg hb hc _ _ F hf).trans
    (add_le_add (hbound hC (le_max_left ..)) le_rfl)⟩
  have hs := (iid_capacity hg1 hg2 hb hc hi F hf.aspect_real (unit_rt F hf.2)).2
  have hx : 0 ≤ deviation γ F := sum_nonneg fun _ _ => sq_nonneg _
  exact sub_nonneg.mpr ((le_add_of_nonneg_right (by positivity)).trans hs)

end ManovaMoments
