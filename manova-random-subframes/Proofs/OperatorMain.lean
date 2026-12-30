module

public import Proofs.OperatorFinite
public import Proofs.OperatorLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}
open ConvexLaw
variable {γ p ρ ε : ℝ} {m : Option ℕ} {g : ℝ → ℝ}

theorem finite_comparison [Nonempty ι] [Nonempty J] (F : Matrix J ι ℂ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hγ : (Fintype.card J:ℝ) = γ*Fintype.card ι) (he : rt (Fᴴ*F) = Fintype.card ι)
    (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ici 0)) (hf : Midpoint f) :
    sigmaLaw γ p (fun x => f (x/γ)) ≤ active p none F f := by
  exact bernoulli F ⟨hg.1,hg.2,hp.1,hp.2⟩ hγ he f hc hf

theorem limit_comparison
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r s : ℕ → ℝ) (mode : ℕ → Option ℕ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ n, s n ∈ Set.Ioo (0:ℝ) 1)
    (hk : ∀ n k, mode n=some k → (Fintype.card (I n):ℝ)*s n=k)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hn : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 γ)) (hs' : Tendsto s atTop (𝓝 p))
    (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ici 0)) (hf : Midpoint f)
    (ε : ℝ) (heps : 0 < ε) :
    ∀ᶠ n in atTop, sigmaLaw γ p (fun x => f (x/γ)) - ε ≤ active (s n) (mode n) (F n) f := by
  have S : Setup I J r s mode γ p :=
    ⟨fun n => ⟨(hs n).1,(hs n).2,hk n⟩,hγ,hr,⟨hg.1,hg.2,hp.1,hp.2⟩,hn,hr',hs'⟩
  have hp0 := hp.1
  obtain ⟨g,hg,hgf,hh⟩ := hf.approx hc (inv_nonneg.mpr S.limit.hg.le)
    (show 0<p*ε/2 by positivity)
  obtain ⟨z,hz,hz'⟩ := minorant S he hg
  let a := sigmaLaw γ p (fun x => f (x/γ))
  have hl := (((tendsto_const_nhds (x:=(1:ℝ))).sub hs').mul_const (f 0)).add
    (hs'.mul_const (a-ε))
  have ha : (1-p)*f 0+p*(a-ε) < reference γ p g := by
    refine lt_of_lt_of_le ?_ (ref_lower S.limit hc hg hh)
    change _ < (1-p)*f 0+p*a-_
    linarith [mul_pos hp0 heps]
  filter_upwards [hl.eventually_lt hz ha] with n hn
  have hh' := (hn.le.trans (hz' n)).trans (obs_mono (S.plan n) (F n) hgf)
  rw [active,le_div_iff₀ (hs n).1]
  change (a-ε)*s n ≤ _
  linarith only [hh']

end Operator

end ManovaMoments
