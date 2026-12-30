module

public import Proofs.SamplingConverse
public import Proofs.SamplingExponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Sampling
open Filter Topology ConvexLaw Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m : Option ℕ} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}
variable {X Y : Bits ι → ℝ}

variable {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
variable {r s : ℕ → ℝ} {mode : ℕ → Option ℕ}
  {F V : ∀ n, Matrix (J n) (I n) ℂ} {d : ∀ n, J n → ℝ}
  (S : Setup I J r s mode γ p)
include S


omit [∀ n, DecidableEq (J n)] [∀ n, Nonempty (J n)] in
theorem expectation (F : ∀ n, Matrix (J n) (I n) ℂ)
    (hf : ∀ x, 0 ≤ x → |f x| ≤ K) (a : ℝ)
    (h : ∀ ε : ℝ, 0<ε → Tendsto (fun n =>
      chance (s n) (mode n) (deviationEvent (F n) f a ε)) atTop (𝓝 0)) :
    Tendsto (fun n => active (s n) (mode n) (F n) f) atTop (𝓝 a) := by
  let D := fun n => obs (s n) (mode n) (F n) f - ((1-s n)*f 0 + s n*a)
  have ht : Tendsto D atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε he
    have hh := (h (ε/2) (half_pos he)).const_mul (2*K+|f 0-a|)
    rw [mul_zero] at hh
    filter_upwards [hh.eventually (gt_mem_nhds (half_pos he))] with n hn
    rw [Real.dist_eq,sub_zero]
    exact (average_bound (S.plan n) (F n) a hf (half_pos he)).trans_lt (by linarith)
  have hh := (ht.div S.density S.limit.hp.ne').add_const a
  rw [zero_div,zero_add] at hh
  apply hh.congr'
  refine Eventually.of_forall fun n => ?_
  change D n / s n + a = active (s n) (mode n) (F n) f
  rw [active]
  unfold D
  have hp := (S.plan n).hp
  field_simp
  ring

theorem weak_equiv (hF : ∀ n, PosDef (F n*(F n)ᴴ))
    (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n)) :
    Tendsto (fun n => subframeLoss (r n) (F n)/Fintype.card (I n)) atTop (𝓝 0) ↔
    ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) → (∃ K : ℝ, ∀ x, 0 ≤ x → |f x| ≤ K) →
    ∀ ε : ℝ, 0<ε → Tendsto (fun n => chance (s n) (mode n)
      (deviationEvent (F n) f (sigmaLaw γ p (fun x => f (x/γ))) ε)) atTop (𝓝 0) := by
  constructor
  · rintro hd f hc ⟨K,hf⟩ ε hε
    obtain ⟨c,hc',h⟩ := concentrate S hF he hd hc hf hε
    have ht := Real.tendsto_exp_atBot.comp (S.grow.const_mul_atTop_of_neg (neg_neg_of_pos hc'))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun n => chance_pos (S.plan n) _) h
  intro h
  have hc : ContinuousOn (kernel 1) (Set.Ici 0) := by
    unfold kernel
    fun_prop (disch := intro x hx; have hx' : 0 ≤ x := hx; positivity)
  have hh (x : ℝ) (hx : 0 ≤ x) : |kernel 1 x| ≤ 1 := by
    rw [kernel,one_mul,abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  exact S.kernel_reverse hF he (expectation S F hh _ (h _ hc ⟨_,hh⟩))

end Sampling

end ManovaMoments
