module

public import Proofs.SamplingRise
public import Proofs.SamplingEdge
public import Proofs.SamplingMain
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


theorem obstruction (hF : ∀ n, PosDef (F n*(F n)ᴴ))
    (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (hd : Tendsto (fun n => (diagCost (rowProjection (F n)) (r n) +
      offFourth (rowProjection (F n))) / Fintype.card (I n)) atTop (𝓝 0))
    {δ : ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hc : Continuous f)
    (hp : 0 < sigmaLaw γ p (fun x => f (x/γ)))
    (hk : 0<K) (hl : ∀ n, LipschitzBits K (sampleTest (F n) f))
    (hs : ∀ n b, b ∈ success (F n) δ → center (F n) f (f 0) 0 b ≤ 0) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
      chance (s n) (mode n) (success (F n) δ) ≤ exp (-c*Fintype.card (I n)) := by
  let a := sigmaLaw γ p (fun x => f (x/γ))
  have ha := half_pos hp
  have hh := all_convex I J F r s (fun _ => none) γ p ⟨S.limit.hg,S.limit.hr⟩
    ⟨S.limit.hp,S.limit.hq⟩ S.ratio (fun n => ⟨(S.plan n).hp,(S.plan n).hq⟩) (by simp)
    S.dim S.grow S.aspect S.density hF he hd f hc.continuousOn hf (a/2) ha
  have hp' := S.limit.hp
  have ht := S.density.eventually (lt_mem_nhds (half_lt_self hp'))
  let t := p/2 * (a/2)
  have ht' : 0<t := mul_pos (half_pos hp') ha
  have hK := add_pos_of_pos_of_nonneg hk (abs_nonneg (f 0-0))
  have hx := cost_pos hK ht'
  obtain ⟨c,hc',h⟩ := absorb hx hx
  refine ⟨c,hc',?_⟩
  filter_upwards [hh,ht,S.grow.eventually h] with n hn hs' hz
  have hn' : 0 < (Fintype.card (I n):ℝ) := by positivity
  have hm := (S.plan n).hp
  have he' : (Fintype.card (I n):ℝ)*t ≤ E (s n) (center (F n) f (f 0) 0) := by
    change a - a/2 ≤ _ at hn
    rw [active,le_div_iff₀ hm,obs,meanN] at hn
    have hu := mul_le_mul_of_nonneg_right hs'.le ha.le
    change (Fintype.card (I n):ℝ)* (p/2 * (a/2)) ≤ _
    rw [center_mean]
    field_simp at hn
    unfold a at *
    linarith only [hn,mul_le_mul_of_nonneg_left hu hn'.le]
  apply le_trans _ hz
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  apply probability (S.plan n) hK ht' (center_bound (a:=0) (u:=f 0) _ (hl n))
  intro b hb
  exact (show _ ≤ -(center (F n) f (f 0) 0 b - E (s n) (center (F n) f (f 0) 0))
    by linarith only [he',hs n b hb]).trans (neg_le_abs _)

end Sampling

end ManovaMoments
