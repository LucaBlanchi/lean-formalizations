module

public import Proofs.ConvexLawEquiv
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

theorem one_density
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
    (error : Bool) (ρ : ℝ) (hρ : 0 < ρ) (e : ℕ → ℝ)
    (hb : ∀ n, Benchmark (r n) (s n) ρ (e n)) :
    let optimal := Tendsto (fun n => subframeLoss (r n) (F n)/Fintype.card (I n)) atTop (𝓝 0)
    (Tendsto (fun n => gapTerm error (mode n) (r n) (s n) ρ (e n) (F n)) atTop (𝓝 0) ↔ optimal) ∧
    (optimal ↔ ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → |f x| ≤ K*(1+x)) →
      Tendsto (fun n => active (s n) (mode n) (F n) f) atTop
        (𝓝 (sigmaLaw γ p (fun x => f (x/γ))))) := by
  have S : Setup I J r s mode γ p :=
    ⟨fun n => ⟨(hs n).1,(hs n).2,hk n⟩,hγ,hr,⟨hg.1,hg.2,hp.1,hp.2⟩,hn,hr',hs'⟩
  exact ⟨S.gap_iff hF he error ρ hρ e hb,S.active_iff hF he⟩

end ConvexLaw

end ManovaMoments
