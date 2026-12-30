module

public import Proofs.ConvexLawKernelLimit
public import Proofs.ConvexLawScoreLimit
public import Proofs.ConvexLawScalar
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


theorem Setup.gap (hV : ∀ n, V n*(V n)ᴴ=1)
    (hD : Tendsto (fun n => defect (r n) (V n)) atTop (𝓝 0))
    (u : ∀ n, J n → ℝ) (hu : ∀ n i, 0 ≤ u n i) (hs : ∀ n, ∑ i, u n i = Fintype.card (I n))
    (hF : ∀ n, (F n)ᴴ*F n = sandwich (V n) (u n))
    (hc : ContinuousOn f (Set.Ici 0)) (hf : ConvexOn ℝ (Set.Ici 0) f) (he : 0 < ε) :
    ∀ᶠ n in atTop, obs (s n) (mode n) (base (r n) (V n)) f -
      obs (s n) (mode n) (F n) f ≤ ε := by
  let M := γ⁻¹ + 1
  have hm : γ⁻¹ < M := lt_add_one _
  have hm0 := (inv_pos.mpr S.limit.hg).trans hm
  obtain ⟨c,K,h,hh,ht⟩ := support_exists hf hc hm0.le (show 0 < ε/3 by positivity)
  have hk := ht.bound
  let L := ((M+2)*K+1)/(ε/3)
  have hl : 0 < L := by unfold L; positivity
  have hL : ((M+2)*K+1)/L = ε/3 := by unfold L;field_simp
  have hn (n) : (0:ℝ) < Fintype.card (I n) := by positivity
  let d := fun n => drift L (r n) (u n) (Fintype.card (I n))
  have hd (n) : ∑ i, d n i = 0 := drift_sum (S.ratio n).1 _ (hn n) (S.dim n) L
  have hd' : ∀ᶠ n in atTop, ∀ i, |d n i| ≤ L+M := by
    filter_upwards [S.inv_lt hm] with n he'
    exact fun i => (drift_bound (S.ratio n).1 (hu n) hl.le (hs n) (hn n) i).trans
      (add_le_add_right he' L)
  have hsc := S.score_limit hV hD hm (add_pos hl hm0) hd hd' hh
  filter_upwards [hsc.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)),S.inv_lt hm]
    with n hs' hm'
  have hg := (S.plan n).compare _ _ (hV n) (S.ratio n).1 hm' (u n) (hu n) (hs n) (hF n) hl ht
  have ha := (S.plan n).obs_id _ (base_energy _ (hV n) (S.ratio n).1 (S.dim n))
  have hb := (S.plan n).obs_id (F n) (by rw [hF n,sandwich_trace _ (hV n),hs n])
  have heq : (fun x => f x-c*x) = fun x => f x-c*id x := rfl
  change _ - response _ _ _ _ (d n) _ ≤ _ at hg
  rw [heq,obs_sub,obs_sub,obs_mul,obs_mul,ha,hb,hL] at hg
  linarith only [hg,hs']

end ConvexLaw

end ManovaMoments
