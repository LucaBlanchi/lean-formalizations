module

public import Proofs.Single.Scaled

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
open Power Local
variable {p d : ℕ} [hp : Fact p.Prime]

theorem together (hs : 2 ≤ 2*d+1) {Y I : Type} [Fintype I] [Fintype Y]
    (F : Y → C (Tokens p) (Layer p (2*d+1)) I)
    (hc : ∀ a : ℕ, a < p^(2*d+1) →
      ∃ k : I → Prop, calibrated F k (factor p d) (1 + (p-1)*a)) :
    ∃ (A : Type) (_ : Fintype A) (w : FreeGroup A),
      let Γ := PresentedGroup {w}
      Separates Γ ∧ (∀ α : ℤ_[p], InjectiveAcross Γ (Space p (2*d+1)) (fun _ => α)) ∧
      (∀ (S : Set ℕ) (z : ℤ), ∃ y : ℕ → ℤ_[p], Outcome p S z y ∧
        InjectiveAcross Γ (Space p (2*d+1)) y) := by
  let s := 2*d+1
  obtain ⟨π,hπ,hl,ht⟩ := specialize p s
  obtain ⟨U,hU⟩ := Label.generators (dense p s) π
  have hp' : Function.Surjective π := by
    intro x
    obtain ⟨u,hu⟩ := hπ x
    exact ⟨dense p s u,hu⟩
  let W := (column F).word
  have good (a r : ℕ) (b w u v : ℤ_[p]) (y : ℕ → ℤ_[p]) (ha : a < p^s)
      (hf : fits d a r b w u v y) : InjectiveAcross (Single.GroupOf (↥U) W) (Space p s) y := by
    obtain ⟨k,hk⟩ := hc a ha
    obtain ⟨θ,hθ⟩ := Single.realize p (dense p s) π
      (invmark (mark (Covers.marking r b w u v) k)) (column F) (dense_inj p hs) hl hπ U hU
    exact all_chains hs π hp' ht F k r b w u v θ hθ _ _ hk y hf
  refine ⟨_,inferInstanceAs (Fintype (Letters (↥U) (Y ⊕ Tags (Tokens p) (Layer p s) I))),
    Double.rel (tail (↥U) W),Double.discriminates _,?_,?_⟩
  · intro α
    obtain ⟨a,r,b,ha,h⟩ := uniform d α
    exact good a r b 1 1 1 _ ha h
  · intro S z
    obtain ⟨a,r,b,w,u,v,y,ha,h,hO⟩ := selective p d S z
    exact ⟨y,hO,good a r b w u v y ha h⟩

end PadicBetti.Single
