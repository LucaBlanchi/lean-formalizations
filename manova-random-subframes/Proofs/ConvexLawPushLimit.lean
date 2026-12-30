module

public import Proofs.ConvexLawPush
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
variable {A B Z : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

omit [DecidableEq κ] in
theorem push_test {m : Option ℕ} [Nonempty ι]
    (hv : Valid (Fintype.card ι) p m) (F : Matrix κ ι ℂ) (ht : 0 < t) :
    obs p m F (fun x => kernel t (unitize x)) =
      (1-(-t)*obs p m F (kernel (1+t)))/(1+t) := by
  refine (obs_congr p m F (unitize_kernel t ht)).trans ?_
  simp only [div_eq_inv_mul,obs_mul,obs_sub,hv.obs_one]

theorem push_ref (hi : Interior γ p) (ht : 0 < t) :
    reference γ p (fun x => kernel t (unitize x)) =
      (1-(-t)*reference γ p (kernel (1+t)))/(1+t) := by
  refine (ref_congr hi (g:=fun x => (1-(-t)*kernel (1+t) x)/(1+t))
    (fun x hx => unitize_kernel t ht x hx.1)).trans ?_
  have h := ref_form hi le_rfl
  have hc : ContinuousOn (fun x => -t*kernel (1+t) x) (Set.Icc (0:ℝ) γ⁻¹) := by
    unfold kernel
    fun_prop (disch := intro x hx;have := hx.1;positivity)
  simp only [div_eq_inv_mul,h.mul]
  rw [h.sub continuousOn_const hc,h.mul,ref_const hi]

variable {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
variable {r s : ℕ → ℝ} {mode : ℕ → Option ℕ}
  {F V : ∀ n, Matrix (J n) (I n) ℂ} {d : ∀ n, J n → ℝ}
  (S : Setup I J r s mode γ p)
include S


theorem Setup.push_limit (hF : ∀ n, PosDef (F n*(F n)ᴴ))
    (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (hd : Tendsto (fun n => subframeLoss (r n) (F n)/Fintype.card (I n)) atTop (𝓝 0))
    (hf : ContinuousOn f (Set.Icc (0:ℝ) 1)) :
    Tendsto (fun n => obs (s n) (mode n) (F n) (fun x => f (unitize x))) atTop
      (𝓝 (reference γ p (fun x => f (unitize x)))) := by
  let X := fun n (g : ℝ → ℝ) => obs (s n) (mode n) (F n) (fun x => g (unitize x)) -
    reference γ p (fun x => g (unitize x))
  have H : Family 1 X := ⟨2,by norm_num,Eventually.of_forall fun n =>
    form_diff (push_form (S.plan n) (F n)) (ref_push_form S.limit)⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine ((H.kernels zero_le_one ?_ hf).2.norm.trans ?_)
  · intro t ht
    have hr : 0 < 1+t := by positivity
    have hh := S.kernel_limit he hr _ hd fun n e hb => by
      have hu := upper (F n) (S.plan n).hp (S.plan n).hq (S.ratio n).1 (S.ratio n).2 hr
        (S.dim n) (he n) (hF n) hb
      simpa only [mul_div_assoc] using (S.plan n).upperIf (F n) (he n) hr _ hu
    unfold X
    simp_rw [push_test (S.plan _) _ ht,push_ref S.limit ht]
    have h1 := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hh.const_mul (-t))).div_const (1+t)
    simpa using h1.sub_const ((1-(-t)*reference γ p (kernel (1+t)))/(1+t))
  simp

end ConvexLaw

end ManovaMoments
