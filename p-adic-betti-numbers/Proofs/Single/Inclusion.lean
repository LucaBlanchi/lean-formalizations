module

public import Proofs.Single.Specialize

public import Proofs.Embedded

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
namespace Local
open Matrix Power Power.Congruence
variable {p s : ℕ} [hp : Fact p.Prime]

open Covers Affine
variable {L : Subgroup (Two ℤ_[p])}
def incl (h : L ≤ closed p) : Target p × L →* Big p :=
  (MonoidHom.id _).prodMap (Subgroup.inclusion h)
variable (h : L ≤ closed p)

lemma incl_pair (g : Target p × L) :
    (incl h g).1 = g.1 ∧ (incl h g).2.val = g.2.val := ⟨rfl,rfl⟩

lemma incl_inj : Function.Injective (incl h) := by
  intro x y he
  apply Prod.ext
  · rw [← (incl_pair h x).1,← (incl_pair h y).1,he]
  apply Subtype.ext
  rw [← (incl_pair h x).2,← (incl_pair h y).2,he]

lemma incl_cont : Continuous (incl h) :=
  continuous_fst.prodMk (continuous_snd.subtype_val.subtype_mk _)

lemma incl_test (n : ℕ) (g : Target p × L) :
    incl h g ∈ filtration p n ↔ g.1 ∈ Target.levels p n ∧ proj p n g.2.val = 1 := by
  rw [filtration_iff,(incl_pair h g).1,(incl_pair h g).2]

end Local
end PadicBetti.Single
