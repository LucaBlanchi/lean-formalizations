module
public import Proofs

@[expose] public section
noncomputable section
namespace Alexander
open Function Finset
variable {A B I : Type} [AddCommGroup A] [AddCommGroup B] [Fintype I]

variable (r : A →+ A) (s : B →+ B) [Fintype A] [Fintype B]

theorem criterion (hr : Bijective r) (hu : Bijective (mirror r))
    (hs : Bijective s) (hv : Bijective (mirror s)) :
    equivalent r s ↔ same (doubleR r) (doubleR s) := by
  exact classification r s hr hu hs hv

theorem example81 :
    Nat.card H = 81 ∧ Function.Bijective R ∧ Function.Bijective (mirror R) ∧
    (special X₃ - (special X₃).transpose).det = 1 ∧
    colors R (special X₃) = 3^14 ∧ colors (mirror R) (special X₃) = 3^15 ∧
    ¬ equivalent R (mirror R) := by
  exact concrete

end Alexander
