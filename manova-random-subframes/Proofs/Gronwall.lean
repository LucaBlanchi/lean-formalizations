module

public import Proofs.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem gronwall_mask {p C : ℝ} (hp : 0 < p) (hq : p < 1) (hc : 0 ≤ C)
    (f g : ℝ → Bits ι → ℝ)
    (hf : ∀ s ∈ Set.Icc (0:ℝ) p, ∀ b, 0 ≤ f s b)
    (hd : ∀ s ∈ Set.Icc (0:ℝ) p, ∀ b, HasDerivAt (fun x => f x b) (g s b) s)
    (hb : ∀ s ∈ Set.Icc (0:ℝ) p, ∀ b, (1-s)*g s b + updates (f s) b ≤ C*f s b) :
    E p (f p) ≤ Real.exp (C/(1-p)*p) * f 0 (fun _ => false) := by
  let a := C/(1-p)
  let F (s : ℝ) := E s (f s)
  let G (s : ℝ) := (∑ b, dmass s b * f s b) + E s (g s)
  let W (s : ℝ) := Real.exp (-a*s)*F s
  have hw (s) (hs : s ∈ Set.Icc (0:ℝ) p) :
      HasDerivAt W (Real.exp (-a*s)*(-a)*F s+Real.exp (-a*s)*G s) s := by
    have hu : HasDerivAt (fun x : ℝ => -a*x) (-a) s := by simpa using (hasDerivAt_id' s).const_mul (-a)
    exact hu.exp.mul (moving_mean s (hd s hs))
  have hs : AntitoneOn W (Set.Icc (0:ℝ) p) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 p)
    · exact fun s hs => (hw s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hw s (interior_subset hs)).differentiableAt.differentiableWithinAt
    intro s h
    have h' := interior_subset h
    rw [interior_Icc] at h
    rw [(hw s h').deriv]
    have hden : Density s := ⟨h'.1,h'.2.trans hq.le⟩
    have hh := E_mono hden (hb s h')
    rw [E_add,E_mul,E_mul,←updates_mean h.1] at hh
    have hq' := sub_pos.mpr hq
    have hx : 0 ≤ a*F s := mul_nonneg (div_nonneg hc hq'.le) (E_pos hden (hf s h'))
    have hu : (1-s)*G s ≤ C*F s := by
      unfold G F;linarith
    have hv : G s ≤ a*F s := by
      refine le_of_mul_le_mul_left (hu.trans ?_) (sub_pos.mpr (h'.2.trans_lt hq))
      have ha : (1-p)*a = C := mul_div_cancel₀ _ hq'.ne'
      rw [←ha, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [h'.2]) hx
    linarith only [mul_le_mul_of_nonneg_left hv (Real.exp_nonneg (-a*s))]
  have hh := hs (Set.left_mem_Icc.mpr hp.le) (Set.right_mem_Icc.mpr hp.le) hp.le
  unfold W F at hh
  rw [mul_zero,Real.exp_zero,one_mul,E_zero,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  exact hh

end ManovaMoments
