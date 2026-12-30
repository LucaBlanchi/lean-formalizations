module

public import Proofs.SamplingBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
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

theorem absorb {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℝ in atTop,
      (n+1)*(2*exp (-a*n)) + (n+1)*(2*exp (-b*n)) ≤ exp (-c*n) := by
  let c := min a b/2
  have hc : 0<c := half_pos (lt_min ha hb)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).add
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc)
  simp only [rpow_one,rpow_zero,one_mul,zero_add] at ht
  refine ⟨c,hc,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),eventually_ge_atTop 0]
    with n hn hn'
  have ha' : 2*c ≤ a := by unfold c;linarith [min_le_left a b]
  have hb' : 2*c ≤ b := by unfold c;linarith [min_le_right a b]
  have hu {x : ℝ} (hx : 2*c ≤ x) : (n+1)*(2*exp (-x*n)) ≤ exp (-c*n)/2 := by
    have hl := exp_le_exp.mpr (show -x*n ≤ -c*n + -c*n by nlinarith)
    rw [exp_add] at hl
    have hmul := mul_le_mul_of_nonneg_left hl (show 0 ≤ (n+1)*2 by positivity)
    linarith only [hmul,mul_le_mul_of_nonneg_right hn.le (exp_pos (-c*n)).le]
  exact (add_le_add (hu ha') (hu hb')).trans_eq (add_halves _)

variable {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
variable {r s : ℕ → ℝ} {mode : ℕ → Option ℕ}
  {F V : ∀ n, Matrix (J n) (I n) ℂ} {d : ∀ n, J n → ℝ}
  (S : Setup I J r s mode γ p)
include S


theorem concentrate (hF : ∀ n, PosDef (F n*(F n)ᴴ))
    (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (hd : Tendsto (fun n => subframeLoss (r n) (F n)/Fintype.card (I n)) atTop (𝓝 0))
    (hc : ContinuousOn f (Set.Ici 0)) (hf : ∀ x, 0 ≤ x → |f x| ≤ K) (hε : 0 < ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
      chance (s n) (mode n) (deviationEvent (F n) f (sigmaLaw γ p (fun x => f (x/γ))) ε) ≤
        exp (-c*Fintype.card (I n)) := by
  let q := p/4
  have hp := S.limit.hp
  have hq : 0<q := by unfold q;positivity
  let η := ε*q/6
  have hη : 0<η := by unfold η; positivity
  have hk := (abs_nonneg _).trans (hf 0 le_rfl)
  let a := sigmaLaw γ p (fun x => f (x/γ))
  obtain ⟨g,⟨C,hC,hg⟩,hh⟩ := stable_approx hc hf hη
  obtain ⟨c,hc',h⟩ := absorb (cost_pos zero_lt_one hq)
    (cost_pos (add_pos_of_pos_of_nonneg hC (abs_nonneg (f 0-a))) hη)
  have SI : Setup I J r s (fun _ => none) γ p :=
    ⟨fun n => ⟨(S.plan n).hp,(S.plan n).hq,by simp⟩,S.dim,S.ratio,S.limit,S.grow,S.aspect,S.density⟩
  have ht := SI.linear hF he hd hc hk (fun x hx =>
    (hf x hx).trans (le_mul_of_one_le_right hk (by linarith)))
  have ht' := ht.sub (((tendsto_const_nhds (x:=(1:ℝ))).sub S.density).mul_const (f 0) |>.add
    (S.density.mul_const a))
  rw [show reference γ p f - ((1-p)*f 0+p*a)=0 from sub_self _] at ht'
  refine ⟨c,hc',?_⟩
  have hp' : 2*q < p := by unfold q;linarith
  filter_upwards [S.grow.eventually h,S.density.eventually (lt_mem_nhds hp'),
    Metric.tendsto_nhds.mp ht' η hη] with n hn hn' hd'
  rw [Real.dist_eq,sub_zero] at hd'
  exact (finite_concentration (S.plan n) _ (he n) hh hC (hg _ _ _) hq hn'.le hε hη
    (by unfold η;linarith) hd'.le).trans hn

end Sampling

end ManovaMoments
