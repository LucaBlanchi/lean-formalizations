module

public import Proofs.ConvexLawPushLimit
public import Proofs.ConvexLawPull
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

variable {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
variable {r s : ℕ → ℝ} {mode : ℕ → Option ℕ}
  {F V : ∀ n, Matrix (J n) (I n) ℂ} {d : ∀ n, J n → ℝ}
  (S : Setup I J r s mode γ p)
include S


variable (hF : ∀ n, PosDef (F n*(F n)ᴴ))
  (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
  (hd : Tendsto (fun n => subframeLoss (r n) (F n)/Fintype.card (I n)) atTop (𝓝 0))
include hF he hd

theorem Setup.capped (hl : γ⁻¹ ≤ L) (hf : ContinuousOn f (Set.Ici 0)) :
    Tendsto (fun n => obs (s n) (mode n) (F n) (fun x => f (min x L))) atTop
      (𝓝 (reference γ p f)) := by
  have hl' := (inv_pos.mpr S.limit.hg).le.trans hl
  have hh := unpack_ok hl'
  have hc : ContinuousOn (fun x => f (unpack L x)) (Set.Icc (0:ℝ) 1) :=
    hf.comp hh.1 (fun _ hx => hh.2 _ hx)
  have ht := S.push_limit hF he hd hc
  have heq : reference γ p (fun x => f (unpack L (unitize x))) = reference γ p f := by
    refine ref_congr S.limit fun x hx => ?_
    rw [unpack_eq hl' hx.1,min_eq_left (hx.2.trans hl)]
  rw [heq] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n => obs_congr _ _ _ (fun x hx => congrArg f (unpack_eq hl' hx))

omit he in
theorem Setup.ref_mean : reference γ p id = p := by
  choose V hV hv _ using fun n => decompose (F n) (hF n)
  have hD : Tendsto (fun n => defect (r n) (V n)) atTop (𝓝 0) := by
    apply squeeze_zero _ _ hd
    · exact fun n => div_nonneg (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (offFourth_pos _))
        (by positivity)
    intro n
    rw [defect,subframeLoss,hv]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
      (by positivity)
  have ht := S.base_limit hV hD (lt_add_one γ⁻¹) continuousOn_id
  exact tendsto_nhds_unique_of_eventuallyEq ht S.density (Eventually.of_forall fun n =>
    (S.plan n).obs_id _ (base_energy _ (hV n) (S.ratio n).1 (S.dim n)))

theorem Setup.linear (hc : ContinuousOn f (Set.Ici 0)) (hk : 0 ≤ K)
    (hf : ∀ x, 0 ≤ x → |f x| ≤ K*(1+x)) :
    Tendsto (fun n => obs (s n) (mode n) (F n) f) atTop (𝓝 (reference γ p f)) := by
  let L := max γ⁻¹ 1
  have hl : γ⁻¹ ≤ L := le_max_left ..
  have hl' : 1 ≤ L := le_max_right ..
  have hm := S.capped hF he hd hl continuousOn_id
  rw [S.ref_mean hF hd] at hm
  have ha := S.capped hF he hd (show γ⁻¹ ≤ 2*L by linarith) hc
  have hb : Tendsto (fun n => 8*K*(s n - obs (s n) (mode n) (F n) (fun x => min x L)))
      atTop (𝓝 0) := by simpa using (S.density.sub hm).const_mul (8*K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using ha.sub hb) (by simpa only [add_zero] using ha.add hb) ?_ ?_
  · intro n
    have hh := obs_mono (S.plan n) (F n) (f:=fun x => f (min x (2*L)) - f x)
      (g:=fun x => 8*K*(id x - min x L)) (fun x hx => by
        simpa [abs_sub_comm (f x)] using
          (show f (min x (2*L))-f x ≤ _ from (le_abs_self _).trans
            ((abs_sub_comm ..).trans_le (tail_loss hf hk hl' hx))))
    rw [obs_sub,obs_mul,obs_sub,(S.plan n).obs_id _ (he n)] at hh
    linarith
  intro n
  have hh := obs_mono (S.plan n) (F n) (f:=fun x => f x-f (min x (2*L)))
    (g:=fun x => 8*K*(id x - min x L)) (fun x hx => (le_abs_self _).trans (tail_loss hf hk hl' hx))
  rw [obs_sub,obs_mul,obs_sub,(S.plan n).obs_id _ (he n)] at hh
  linarith

end ConvexLaw

end ManovaMoments
