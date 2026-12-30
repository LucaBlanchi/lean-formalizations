module
public import Proofs.Raj.Combo

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def beat (i j r s : ℤ) (p : ℕ) : C(Shift,ℂ) :=
  if r = s ∧ i+j = 0 then 0 else (repeatW (pairW i j r s) p).value

lemma beat_le (i j r s : ℤ) (p : ℕ) (x : Shift) : ‖beat i j r s p x‖ ≤ 1 := by
  unfold beat; split <;> simp [Word.unit]

lemma beat_eq (ρ : Measure Torus) [IsProbabilityMeasure ρ] (i j r s : ℤ) (p : ℕ) (x : Shift) :
    beat i j r s p x = ((x r:ℂ)^p)^i * ((x s:ℂ)^p)^j - if r = s ∧ i+j = 0 then 1 else 0 := by
  unfold beat
  split
  next h =>
    obtain ⟨rfl,h⟩ := h
    rw [← zpow_add₀ (by simp),h,zpow_zero,sub_self];rfl
  next h =>
    rw [(rep ρ _ p).2,(pair_val ρ i j r s).2,mul_pow,sub_zero]
    simp only [← zpow_natCast,← zpow_mul,mul_comm i,mul_comm j]

variable {p : ℕ → ℕ} {i j : ℤ}

omit [IsProbabilityMeasure μ] in
lemma beat_decay (h : Law ρ μ) (hd : Fades ρ) (hij : i ≠ 0 ∨ j ≠ 0)
    (hp : Tendsto p atTop atTop) (r s n : ℕ → ℤ) (a b : Word) :
    Tendsto (fun m => ∫ x, a.value x * b.value (rotate (n m) x) *
      beat i j (r m) (s m) (p m) x ∂μ) atTop (𝓝 0) := by
  obtain ⟨c,hc,g⟩ := uniform_gap hd i j hij
  let d (m : ℕ) := prod a (moved (n m) b)
  let w (m : ℕ) := prod (d m) (repeatW (pairW i j (r m) (s m)) (p m))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_order.mpr
  refine ⟨fun z hz => Eventually.of_forall fun _ => hz.trans_le (norm_nonneg _),?_⟩
  intro z hz
  have t := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hp).atTop_mul_const hc
  obtain ⟨B,hB⟩ := (Real.tendsto_exp_atBot.eventually (gt_mem_nhds hz)).exists
  filter_upwards [t.eventually (eventually_ge_atTop (‖vec ρ a‖+‖vec ρ b‖+|B|+2))] with m hm
  by_cases e : r m = s m ∧ i+j = 0
  · simpa [beat,e] using hz
  have eq : (fun x => a.value x * b.value (rotate (n m) x) *
      beat i j (r m) (s m) (p m) x) = (w m).value := by
    funext x; simp [w,d,value,moved_value,beat,e]
  rw [eq,h,Complex.norm_exp]
  apply lt_of_le_of_lt (Real.exp_le_exp.mpr _) hB
  have u : ‖vec ρ (d m)‖ ≤ ‖vec ρ a‖+‖vec ρ b‖ := by
    unfold d
    simp only [vec,poly,map_add]
    exact (norm_add_le _ _).trans (by rw [show ‖(ContinuousMap.toLp 2 ρ ℂ) (moved _ b).poly‖ = _ from moved_norm (ρ:=ρ) b (n m)];exact le_rfl)
  have v : vec ρ (w m) = vec ρ (d m) + (p m) • vec ρ (pairW i j (r m) (s m)) := by
    rw [← (rep ρ _ (p m)).1];simp only [w,vec,poly,map_add]
  have a1 := norm_sub_le (vec ρ (w m)) (vec ρ (d m))
  rw [show vec ρ (w m) - vec ρ (d m) = _ from sub_eq_iff_eq_add'.mpr v,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast] at a1
  have a2 := mul_le_mul_of_nonneg_left (g _ _ (not_and_or.mp e)) (Nat.cast_nonneg (α:=ℝ) (p m))
  change _ ≤ (p m:ℝ)*c at hm
  rw [← Complex.ofReal_pow,← Complex.ofReal_neg,show (2:ℂ) = ((2:ℝ):ℂ) from by norm_num,
    ← Complex.ofReal_div,Complex.ofReal_re]
  nlinarith [neg_le_abs B,abs_nonneg B]

end SpectralMultiplicity.Raj
