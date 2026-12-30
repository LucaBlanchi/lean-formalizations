module

public import Proofs.ConvexLawSetup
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

theorem two_sided {a x : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hr : 0 < ρ) (hk : 0 < K)
    (h : ∀ t : ℝ, |t| * K ≤ 1 → ∀ᶠ n in atTop, ρ*t*x n ≤ a n + (ρ*t)^2*K^2) :
    Tendsto x atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let t := min (1/K) (ε/2/(ρ*K^2))
  have ht : 0<t := by unfold t; positivity
  have ht1 : t*K ≤ 1 := (le_div_iff₀ hk).mp (min_le_left _ _)
  have ht2 : t*(ρ*K^2) ≤ ε/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h1 := h t (by rwa [abs_of_pos ht])
  have h2 := h (-t) (by rwa [abs_neg,abs_of_pos ht])
  filter_upwards [h1,h2,ha.eventually (gt_mem_nhds
    (show 0 < ρ*t*(ε/2) by positivity))] with n hn hn' hε
  rw [Real.dist_eq,sub_zero,abs_lt]
  have hq := mul_le_mul_of_nonneg_left ht2 (mul_pos hr ht).le
  constructor <;> apply lt_of_mul_lt_mul_left _ (mul_pos hr ht).le <;> linarith

variable {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
variable {r s : ℕ → ℝ} {mode : ℕ → Option ℕ}
  {F V : ∀ n, Matrix (J n) (I n) ℂ} {d : ∀ n, J n → ℝ}
  (S : Setup I J r s mode γ p)
include S


theorem Setup.score_limit (hV : ∀ n, V n*(V n)ᴴ=1)
    (hD : Tendsto (fun n => defect (r n) (V n)) atTop (𝓝 0))
    (hM : γ⁻¹ < M) (hK : 0 < K) (hd : ∀ n, ∑ i, d n i = 0)
    (hB : ∀ᶠ n in atTop, ∀ i, |d n i| ≤ K)
    (hf : ContinuousOn f (Set.Icc (0:ℝ) M)) :
    Tendsto (fun n => response (s n) (mode n) (r n) (V n) (d n) f) atTop (𝓝 0) := by
  let X := fun n => response (s n) (mode n) (r n) (V n) (d n)
  have H : Family M X := by
    refine ⟨K,hK,?_⟩
    filter_upwards [S.inv_lt hM,hB] with n hm hb
    exact (S.plan n).response_form (hV n) (S.ratio n).1 hm hb
  have hm := (inv_pos.mpr S.limit.hg).le.trans hM.le
  refine (H.squares hm ?_ hf).2
  intro ρ hr
  apply two_sided (S.rate_limit ρ hD) hr hK
  intro t ht
  filter_upwards [hB] with n hn
  exact (S.plan n).slope_bound _ (hV n) (S.ratio n).1 (S.ratio n).2 (S.dim n) hr
    (d n) (hd n) hn ht

end ConvexLaw

end ManovaMoments
