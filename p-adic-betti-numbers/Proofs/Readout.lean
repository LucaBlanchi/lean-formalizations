module

public import Proofs.Period
public import Proofs.Bank

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical Affine

namespace Expr

variable {Γ Q R X T K : Type} [Group Γ] [Fintype Γ] [Group Q] [Finite Q] [Group R] [Finite R]
  [Field K]

theorem readout_rank_eq (π : Γ →* Q) (σ : Γ →* R) (hπ : Function.Surjective π)
    (hσ : Function.Surjective σ) [NeZero (Fintype.card π.ker : K)]
    [NeZero (Fintype.card σ.ker : K)]
    (a h : Γ) (gen : ∀ g, ∃ i j : ℕ, g = a^i*h^j) (d : ℕ)
    (hp : Period (π a) (π h) d) (hs : Period (σ a) (σ h) d)
    (S : Set (Expr X T)) (F : T → Γ) (x : X)
    (fixes : ∀ f ∈ LinearMap.range (readout S (trans K F) x), ∀ g, f (g*h) = f g) :
    Module.finrank K (LinearMap.range (readout S (trans K (π ∘ F)) x)) =
      Module.finrank K (LinearMap.range (readout S (trans K (σ ∘ F)) x)) := by
  rw [← pull_rank π hπ,← pull_rank σ hσ,descent π hπ,descent σ hσ]
  apply congrArg (fun U : Submodule K (Γ → K) => Module.finrank K U)
  ext f
  constructor
  · intro hf
    exact ⟨hf.1,fixed_transfer π σ hσ a h gen d hp hs f (fixes f hf.1) hf.2⟩
  · intro hf
    exact ⟨hf.1,fixed_transfer σ π hπ a h gen d hs hp f (fixes f hf.1) hf.2⟩

theorem fixed_of_row {Q : Type} [Group Q] (S : Set (Expr X T)) (F : T → Q) (x : X)
    (t : T) (h : Letters.diff t (Expr.atom x) ∈ S)
    (f : Q → K) (hf : f ∈ LinearMap.range (readout S (trans K F) x)) (g : Q) :
    f (g * F t) = f g := by
  obtain ⟨u,rfl⟩ := hf
  have E := sub_eq_zero.mp (show trans K F t (u.val x) - u.val x = 0 from u.property _ h)
  exact congrFun E g

theorem unit_rank {Q : Type} [Group Q] (S : Set (Expr Unit T)) (F : T → Q) :
    Module.finrank K (LinearMap.range (readout S (trans K F) ())) =
      Module.finrank K (sol S (trans K F)) :=
  LinearMap.finrank_range_of_inj (fun _ _ h => Subtype.ext (funext fun _ => h))

end Expr

end PadicBetti.Covers
