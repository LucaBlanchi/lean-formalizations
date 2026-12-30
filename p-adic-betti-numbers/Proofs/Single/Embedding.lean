module

public import Proofs.Single.Double

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Finset
open Power Filter
open Power.Grid
open FreeGroup (of)
namespace Double
variable {A P Q : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [CompactSpace P] [Group Q] (w : FreeGroup A)

theorem discriminates [Finite A] (s : Finset (Source w)) :
    ∃ f : Source w →* FreeGroup Bool, ∀ x ∈ s, x ≠ 1 → f x ≠ 1 := by
  classical
  let := Fintype.ofFinite A
  let m := Fintype.card (Half A) + 1
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨g⟩ : Nonempty (Half A ↪ ZMod m) :=
    Function.Embedding.nonempty_of_card_le (by rw [ZMod.card]; exact Nat.le_succ _)
  let J := (encode m).comp (FreeGroup.map (fun x => (g x,true)))
  have hj : Function.Injective J :=
    Grid.injective.comp (FreeGroup.map_injective fun _ _ h => g.injective (congrArg Prod.fst h))
  have he (x : Source w) (_ : x ∈ s) :
      ∀ᶠ k in atTop, x ≠ 1 → twist w k x ≠ 1 := by
    by_cases h : x=1
    · simp [h]
    · simpa [h] using (star w).survives (twist w) (fixes w) (turns w) (generated w) h
  obtain ⟨k,hk⟩ := (eventually_all_finset s |>.mpr he).exists
  exact ⟨J.comp (twist w k),fun x hx h hh => hk x hx h (hj (hh.trans (map_one J).symm))⟩

theorem faithful [Countable (Source w)] (χ : FreeGroup (Half A) →* P)
    (hc : Function.Injective χ) (π : P →* Q) (hπ : IsClosed (π.ker : Set P))
    (h : π (χ (edge w)) = 1) :
    ∃ θ : Source w →* P, Function.Injective θ ∧ (∀ a, θ (row w true a) = χ a) ∧
      ∀ a, π (θ (row w false a)) = π (χ a) := by
  classical
  obtain ⟨θ,hθ,he,c,hc',hl⟩ := (star w).faithful_orbit (twist w) (fixes w)
    (turns w) (generated w) χ hc
  have hk : π (c ()) = 1 := by
    have hu : c ∈ {x : Unit → P | x () ∈ π.ker} := by
      apply closure_minimal _ (hπ.preimage (continuous_apply ())) hc'
      rintro _ ⟨n,rfl⟩
      change π (χ ((star w).P.W ()) ^ n) = 1
      rw [← (star w).edge,map_pow]
      exact (congrArg (fun x => x^n) h).trans (one_pow n)
    exact hu
  refine ⟨θ,hθ,he,fun a => ?_⟩
  change π (θ ((star w).leaf () a)) = _
  rw [hl,map_mul,map_mul,map_inv,hk,one_mul,inv_one,mul_one]
  rfl

end Double
end PadicBetti.Single
