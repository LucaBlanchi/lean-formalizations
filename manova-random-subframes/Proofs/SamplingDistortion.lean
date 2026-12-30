module

public import Proofs.SamplingObstruction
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

theorem subcritical
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r s : ℕ → ℝ) (mode : ℕ → Option ℕ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ n, s n ∈ Set.Ioo (0:ℝ) 1)
    (hk : ∀ n k, mode n=some k → (Fintype.card (I n):ℝ)*s n=k)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hn : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 γ)) (hs' : Tendsto s atTop (𝓝 p))
    (hF : ∀ n, PosDef (F n*(F n)ᴴ)) (hu : ∀ n i, ((F n)ᴴ*F n) i i=1)
    (hd : Tendsto (fun n => (diagCost (rowProjection (F n)) (r n) +
      offFourth (rowProjection (F n))) / Fintype.card (I n)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 ≤ δ) (ht : δ < threshold γ p) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
      chance (s n) (mode n) (success (F n) δ) ≤ Real.exp (-c*Fintype.card (I n)) := by
  have S : Setup I J r s mode γ p :=
    ⟨fun n => ⟨(hs n).1,(hs n).2,hk n⟩,hγ,hr,⟨hg.1,hg.2,hp.1,hp.2⟩,hn,hr',hs'⟩
  have he (n) : rt ((F n)ᴴ*F n) = Fintype.card (I n) := by
    simp [rt,trace,hu]
  rcases lt_max_iff.mp ht with h|h
  · have hl : 0 ≤ leftEdge γ p := div_nonneg (sub_nonneg.mpr S.limit.edges.1) hg.1.le
    have hl' : 0 ≤ 1-δ := by linarith
    apply obstruction S hF he hd (hinge_convex (1-δ)) (by unfold hinge;fun_prop)
      (low_positive S.limit (by linarith)) (show 0<1-δ+1 by linarith)
      (fun n => hinge_jump (F n) hl')
    exact fun n b => low_success (F n) b (by linarith)
  apply obstruction S hF he hd (rise_convex (1+δ)) (by unfold rise;fun_prop)
    (high_positive S.limit (by linarith)) (show 0<1+δ+1+1 by linarith)
    (fun n => rise_jump (F n) (hu n) (by linarith))
  exact fun n b => high_success (F n) b hδ

end Sampling

end ManovaMoments
