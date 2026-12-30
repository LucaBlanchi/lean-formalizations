module

public import Proofs.SamplingWeak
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

theorem empirical_criterion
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
    :
    let optimal := Tendsto (fun n => subframeLoss (r n) (F n)/Fintype.card (I n)) atTop (𝓝 0)
    (optimal ↔ ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) →
      (∃ K : ℝ, ∀ x, 0 ≤ x → |f x| ≤ K) → ∀ ε : ℝ, 0<ε →
      Tendsto (fun n => chance (s n) (mode n)
        (deviationEvent (F n) f (sigmaLaw γ p (fun x => f (x/γ))) ε)) atTop (𝓝 0)) ∧
    (optimal → ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) →
      (∃ K : ℝ, ∀ x, 0 ≤ x → |f x| ≤ K) → ∀ ε : ℝ, 0<ε →
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, chance (s n) (mode n)
        (deviationEvent (F n) f (sigmaLaw γ p (fun x => f (x/γ))) ε) ≤
          Real.exp (-c*Fintype.card (I n))) := by
  have S : Setup I J r s mode γ p :=
    ⟨fun n => ⟨(hs n).1,(hs n).2,hk n⟩,hγ,hr,⟨hg.1,hg.2,hp.1,hp.2⟩,hn,hr',hs'⟩
  refine ⟨weak_equiv S hF he,?_⟩
  rintro hd f hc ⟨K,hf⟩ ε hε
  exact concentrate S hF he hd hc hf hε

end Sampling

end ManovaMoments
