module

public import Proofs.ConvexLawGap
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

theorem all_convex
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r s : ℕ → ℝ) (mode : ℕ → Option ℕ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ n, s n ∈ Set.Ioo (0:ℝ) 1)
    (hk : ∀ n k, mode n=some k → (Fintype.card (I n):ℝ)*s n=k)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hn : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 γ)) (hs' : Tendsto s atTop (𝓝 p))
    (hF : ∀ n, PosDef (F n*(F n)ᴴ)) (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (hd : Tendsto (fun n => (diagCost (rowProjection (F n)) (r n) +
      offFourth (rowProjection (F n))) / Fintype.card (I n)) atTop (𝓝 0))
    (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ici 0)) (hf : ConvexOn ℝ (Set.Ici 0) f)
    (ε : ℝ) (heps : 0 < ε) :
    ∀ᶠ n in atTop, sigmaLaw γ p (fun x => f (x/γ)) - ε ≤ active (s n) (mode n) (F n) f := by
  have S : Setup I J r s mode γ p :=
    ⟨fun n => ⟨(hs n).1,(hs n).2,hk n⟩,hγ,hr,⟨hg.1,hg.2,hp.1,hp.2⟩,hn,hr',hs'⟩
  choose V hV hv hfun using fun n => decompose (F n) (hF n)
  have hD : Tendsto (fun n => defect (r n) (V n)) atTop (𝓝 0) := by
    simpa only [defect,hv] using hd
  have ht := S.base_limit hV hD (lt_add_one γ⁻¹) (hc.mono Set.Icc_subset_Ici_self)
  have hu (n : ℕ) (i : J n) : 0 ≤ lambdas (F n) i := ((hF n).eigenvalues_pos i).le
  have ha (n : ℕ) : ∑ i, lambdas (F n) i = Fintype.card (I n) := by
    rw [←sandwich_trace _ (hV n),←hfun n,he n]
  let a := sigmaLaw γ p (fun x => f (x/γ))
  have hτ : 0 < p*ε/3 := by have := hp.1;positivity
  have hh := S.gap hV hD (fun n => lambdas (F n)) hu ha hfun hc hf hτ
  have ht' := ((tendsto_const_nhds (x:=(1:ℝ))).sub hs').mul_const (f 0)
  have hl := ht'.add (hs'.mul_const (a-ε))
  have ha' : (1-p)*f 0 + p*(a-ε) < reference γ p f - 2*(p*ε/3) := by
    change _ < (1-p)*f 0 + p*a - _
    linarith
  filter_upwards [hh,ht.eventually (lt_mem_nhds (sub_lt_self _ hτ)),
    hl.eventually (gt_mem_nhds ha')] with n hh' ht' hl'
  rw [active,le_div_iff₀ (hs n).1]
  change (a-ε)*s n ≤ _
  linarith only [hh',ht',hl']

end ConvexLaw

end ManovaMoments
