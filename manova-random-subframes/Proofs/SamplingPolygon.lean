module

public import Proofs.SamplingStable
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

theorem grid {d : ℝ} (hd : 0 < d) (he : 0 < ε)
    (hu : ∀ x ∈ Set.Icc (0:ℝ) L, ∀ y ∈ Set.Icc (0:ℝ) L, |x-y| ≤ d → |f x-f y| ≤ ε/2)
    (n : ℕ) (hn : (n:ℝ)*d ≤ L) :
    ∃ g : ℝ → ℝ, Stable g ∧ (∀ x ∈ Set.Icc (0:ℝ) (n*d), |g x-f x| ≤ ε) ∧
      ∀ x, n*d ≤ x → g x=f (n*d) := by
  induction n with
  | zero =>
    refine ⟨_,constant (f 0),?_,by simp⟩
    simp [he.le]
  | succ n ih =>
    let a := (n:ℝ)*d
    have ha : 0 ≤ a := by unfold a;positivity
    rw [Nat.cast_succ,add_mul,one_mul] at hn ⊢
    obtain ⟨g,hg,h1,h2⟩ := ih (by linarith)
    let c := (f (a+d)-f a)/d
    refine ⟨_,hg.add ((stable_ramp ha hd).scale c),?_,?_⟩
    · intro x hx
      rcases le_total x a with h|h
      · rw [ramp_zero hd h,mul_zero,add_zero]
        exact h1 x ⟨hx.1,h⟩
      have hb : a+d ≤ L := hn
      have hx' : x ≤ a+d := hx.2
      have h3 := hu (a+d) ⟨by linarith,hb⟩ a ⟨ha,by linarith⟩
        (by rw [abs_le];constructor <;> linarith)
      have h4 := hu a ⟨ha,by linarith⟩ x ⟨hx.1,hx'.trans hb⟩
        (by rw [abs_le];constructor <;> linarith)
      have hr : |ramp a d x| ≤ d := by
        rw [ramp,hinge,hinge,max_eq_left (sub_nonneg.mpr hx'),max_eq_right (sub_nonpos.mpr h)]
        rw [abs_le]
        constructor <;> linarith
      have ht : |c * ramp a d x| ≤ ε/2 := by
        rw [abs_mul]
        apply (mul_le_mul_of_nonneg_left hr (abs_nonneg c)).trans
        unfold c
        rwa [abs_div,abs_of_pos hd,div_mul_cancel₀ _ hd.ne']
      rw [h2 x h,add_sub_right_comm]
      exact (abs_add_le ..).trans ((add_le_add h4 ht).trans_eq (add_halves ε))
    intro x hx
    unfold c
    rw [h2 x (by linarith),ramp_end hd hx,div_mul_cancel₀ _ hd.ne',add_sub_cancel]

theorem polygon (hc : ContinuousOn f (Set.Ici 0)) (hl : 0 < L) (he : 0 < ε) :
    ∃ g, Stable g ∧ ∀ x : ℝ, 0 ≤ x → |g x-f (min x L)| ≤ ε := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hc.mono (show Set.Icc (0:ℝ) L ⊆ Set.Ici 0 from Set.Icc_subset_Ici_self))) (ε/2) (half_pos he)
  obtain ⟨n,hn⟩ := exists_nat_gt (L/δ)
  have hn' := (div_pos hl hδ).trans hn
  let d := L/n
  have hd : 0<d := div_pos hl hn'
  have hd' : d < δ := (div_lt_iff₀ hn').mpr (by rw [mul_comm];exact (div_lt_iff₀ hδ).mp hn)
  have heq : n*d = L := mul_div_cancel₀ _ hn'.ne'
  obtain ⟨g,hg,h1,h2⟩ := grid (f:=f) hd he (L:=L) (fun x hx y hy h => by
    simpa [Real.dist_eq] using (hu x hx y hy (by rw [Real.dist_eq];exact h.trans_lt hd')).le) n heq.le
  rw [heq] at h1 h2
  refine ⟨g,hg,fun x hx => ?_⟩
  rcases le_total x L with h|h
  · rw [min_eq_left h];exact h1 x ⟨hx,h⟩
  rw [h2 x h,min_eq_right h,sub_self,abs_zero]
  exact he.le

end Sampling

end ManovaMoments
