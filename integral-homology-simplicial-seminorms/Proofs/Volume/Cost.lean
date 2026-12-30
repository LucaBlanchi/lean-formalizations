module
public import Proofs.Volume.Integrate
public import Proofs.Volume.Fills
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open Obstruction

/-- The mapping torus group is countable. -/
instance : Countable E := by
  let : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  exact Function.Injective.countable (f:=fun x : E => (x.left,x.right))
    fun _ _ h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Arbitrarily costly fillings follow from the primitive on the mapping torus. -/
theorem costly : Costly E := by
  obtain ⟨K,hK,h⟩ := int_bound
  intro n
  have hp := regular
  obtain ⟨m,hm⟩ := exists_nat_gt (K*n / (2 * D η))
  refine ⟨meridian^(m+1),longitude,commute_tc.pow_left _,fills_powers m,?_⟩
  intro w hw
  have e := h w
  rw [hw,at_peripheral,Nat.cast_succ] at e
  have r := (div_lt_iff₀ (by positivity : 0 < 2 * D η)).mp hm
  have k := (neg_le_abs _).trans e
  apply le_of_mul_le_mul_left _ hK
  linarith

end ZeroSeminorm.Vol
