module
public import Proofs.UniformUpper
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments.UniformPower
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h δ : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}
open Filter Topology

omit [IsProbabilityMeasure μ] in
theorem supported (hv : ∀ b : ℝ≥0, 0 < μ {x | x ≠ b}) : 0 < μ {x | 0 < x} :=
  (hv 0).trans_le (measure_mono (fun x hx => show (0:ℝ≥0) < x from bot_lt_iff_ne_bot.mpr hx))

theorem limit (hd : 0 < δ) (hv : ∀ b : ℝ≥0, 0 < μ {x | x ≠ b}) (hint : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (γ : ℕ → ℝ) (b : ℕ → ℝ≥0) (hg : ∀ n, γ n ∈ Set.Icc δ (1-δ))
    (hb : ∀ n, 0 < b n) (hc : ∀ n, ∫ t, centred (γ n/(γ n+b n)) (b n) t ∂μ = 0)
    (ι κ : ℕ → Type) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
    (F : ∀ n, Matrix (κ n) (ι n) ℂ) (hf : ∀ n, PosDef (F n*(F n)ᴴ))
    (hγ : ∀ n, (Fintype.card (κ n):ℝ) = γ n*Fintype.card (ι n))
    (he : ∀ n, rt ((F n)ᴴ * F n) = Fintype.card (ι n)) :
    Tendsto (fun n => powerLaw μ (γ n) (b n) - powerCapacity μ (F n)) atTop (𝓝 0) ↔
      Tendsto (fun n => subframeLoss (γ n) (F n)/Fintype.card (ι n)) atTop (𝓝 0) := by
  let gap (n : ℕ) := powerLaw μ (γ n) (b n) - powerCapacity μ (F n)
  let loss (n : ℕ) := subframeLoss (γ n) (F n)/Fintype.card (ι n)
  have hn (n) : (0:ℝ) < Fintype.card (ι n) := by positivity
  have hp (n) : 0 ≤ loss n := div_nonneg
    (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (add_nonneg
      (sum_nonneg fun _ _ => sq_nonneg _) (offFourth_pos _))) (hn n).le
  obtain ⟨K,hK,hl⟩ := lower hd (supported hv) hv hint
  have hl' (n) : loss n ≤ K * gap n := by
    unfold loss; rw [div_le_iff₀ (hn n)]
    simpa only [gap,mul_assoc,mul_comm,mul_left_comm] using
      hl _ _ (hg n) (hb n) (hc n) _ _ (F n) (hf n) (hγ n) (he n)
  have hg' (n) : 0 ≤ gap n := nonneg_of_mul_nonneg_right ((hp n).trans (hl' n)) hK
  change Tendsto gap _ _ ↔ Tendsto loss _ _
  constructor
  · intro h
    exact squeeze_zero hp hl' (by simpa using h.const_mul K)
  intro h
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hg' n),?_⟩
  intro ε hε
  obtain ⟨C,_,hu⟩ := upper hd (supported hv) hint (ε/2) (half_pos hε).le (.inl (half_pos hε))
  have hz : Tendsto (fun n => C * loss n) atTop (𝓝 0) := by simpa using h.const_mul C
  apply (hz.eventually (gt_mem_nhds (half_pos hε))).mono
  intro n hn'
  refine lt_of_le_of_lt (hu _ _ (hg n) (hb n) (hc n) _ _ (F n) (hf n) (hγ n) (he n)) ?_
  change C * loss n + ε/2 < ε
  change C * loss n < ε/2 at hn'
  linarith only [hn']

end ManovaMoments.UniformPower
