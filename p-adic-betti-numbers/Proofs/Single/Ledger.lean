module

public import Proofs.Single.Span

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
open Power Covers
variable {J R H K : Type} [Group H] [Field K]
open Double
open Finset
variable [Fintype J]
variable [Fintype H] [Fintype R] (w : FreeGroup R)

def signs (q : GroupOf J w →* H) : Letters J R → H := fun x => q (PresentedGroup.of x)

theorem basic (K : Type) [Field K] (q : GroupOf J w →* H) (hq : Function.Surjective q) :
    bettiOne K q.ker + Fintype.card H + Module.finrank K (delta w K (signs w q)).range =
      Fintype.card (Letters J R) * Fintype.card H + 1 := by
  let L := jac K (signs w q) (fun _ : Unit => Double.rel (tail J w))
  have hi : Function.Injective (LinearMap.proj () : (Unit → H → K) →ₗ[K] (H → K)) := by
    intro x y he; funext i; cases i; exact he
  have he : Module.finrank K (delta w K (signs w q)).range = Module.finrank K L.range := by
    rw [delta,LinearMap.range_comp]
    exact (L.range.equivMapOfInjective _ hi).finrank_eq.symm
  rw [he]
  have hb := fun (t : PresentedGroup (Set.range (fun _ : Unit => Double.rel (tail J w))) →* H) =>
    Power.betti (fun _ : Unit => Double.rel (tail J w)) t K
  unfold Power.marking at hb
  rw [Set.range_const] at hb
  exact hb q hq

variable {Q : Type} [Group Q] [Fintype Q] (π : H →* Q) (hπ : Function.Surjective π)
include hπ in
theorem ledger (K : Type) [Field K] [NeZero (Fintype.card π.ker : K)]
    (q : GroupOf J w →* H) (hq : Function.Surjective q)
    (hr : ∀ N : Subgroup H, (∀ j, signs w q (.inl (handle j true)) ∈ N) → π.ker ≤ N)
    (m n : ℕ) (hm : m ∣ Fintype.card H)
    (hn : Module.finrank K (delta w K (π ∘ signs w q)).range + n = Fintype.card Q) :
    (bettiOne K q.ker : ZMod m) = 1+n := by
  have hl := cascade (K:=K) w (signs w q) π hπ hr
  have hb := basic w K q hq
  have ha : bettiOne K q.ker + Fintype.card H + Fintype.card H =
      Fintype.card (Letters J R) * Fintype.card H + 1 + n := by omega
  have hc := congrArg (Nat.cast : ℕ → ZMod m) ha
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,(ZMod.natCast_eq_zero_iff _ _).mpr hm,
    add_zero,mul_zero,zero_add] using hc

end PadicBetti.Single
