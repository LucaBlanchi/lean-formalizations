module
public import Proofs.Shift.Skew

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

abbrev Colour := Plane → ℤ

def sign (f : Colour) (v : Plane) := f (-v) - f v
def weigh (f : Colour) : Record →+ ℤ :=
  Finsupp.liftAddHom fun v => zmultiplesHom ℤ (f v)
def count (f : Colour) (x : P) := weigh f (skew x)

lemma weigh_atom (f : Colour) (v : Plane) : weigh f (atom v) = f v := by
  rw [weigh,atom,Finsupp.liftAddHom_apply_single]
  exact one_zsmul _

variable (f : Colour) {x y : P}
lemma count_test (w : P) : count f (test w) = sign f (index w) := by
  rw [count,skew_test,diff,map_sub,weigh_atom,weigh_atom,sign]
lemma count_mul (hx : x ∈ D₂) (hy : y ∈ D₂) :
    count f (x*y) = count f x + count f y := by
  rw [count,((reading hx).mul (reading hy)).eq,map_add];rfl
lemma count_inv (hx : x ∈ D₂) : count f x⁻¹ = -count f x := by
  rw [count,(reading hx).inv.eq,map_neg];rfl
lemma count_cj (hx : x ∈ D₂) (z : P) : count f (cj z x) = count f x := by
  rw [count,((reading hx).conj z).eq];rfl
lemma count_one : count f 1 = 0 := by
  have h := count_mul f D₂.one_mem D₂.one_mem
  rw [one_mul] at h;omega
lemma count_pow (hx : x ∈ D₂) (k : ℤ) : count f (x^k) = k * count f x := by
  let m : D₂ →* Multiplicative ℤ :=
    ⟨⟨fun z => Multiplicative.ofAdd (count f z.val),congrArg Multiplicative.ofAdd (count_one f)⟩,
      fun u v => congrArg Multiplicative.ofAdd (count_mul f u.property v.property)⟩
  have he := congrArg Multiplicative.toAdd (map_zpow m (⟨x,hx⟩ : D₂) k)
  rw [toAdd_zpow,smul_eq_mul] at he
  exact he

variable (n : ℕ)
def K : Subgroup P where
  carrier := {x | x ∈ D₂ ∧ (count f x : ZMod n) = 0}
  one_mem' := ⟨D₂.one_mem,by simp [count_one]⟩
  mul_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    exact ⟨D₂.mul_mem hx hy,by rw [count_mul _ hx hy,Int.cast_add,h,k,zero_add]⟩
  inv_mem' := by
    rintro x ⟨hx,h⟩
    exact ⟨D₂.inv_mem hx,by rw [count_inv _ hx,Int.cast_neg,h,neg_zero]⟩

instance : (K f n).Normal where
  conj_mem := by
    rintro x ⟨hx,h⟩ z
    exact ⟨(derivedSeries_normal P 2).conj_mem _ hx _,by change (count f (cj z x) : ZMod n) = 0; rwa [count_cj _ hx]⟩

abbrev J := P ⧸ K f n
abbrev qmap := QuotientGroup.mk' (K f n)
lemma surj : Surjective (qmap f n) := QuotientGroup.mk'_surjective _
lemma killed : qmap f n x = 1 ↔ x ∈ D₂ ∧ (count f x : ZMod n) = 0 :=
  QuotientGroup.eq_one_iff _
lemma central : derivedSeries (J f n) 2 ≤ Subgroup.center (J f n) := by
  rw [← map_derivedSeries_eq (surj f n)]
  rintro _ ⟨w,hw,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨z,rfl⟩ := surj f n x
  rw [←commutatorElement_eq_one_iff_mul_comm,←map_commutatorElement,killed]
  have hc : cj z w ∈ D₂ := (derivedSeries_normal P 2).conj_mem _ hw _
  refine ⟨D₂.mul_mem hc (D₂.inv_mem hw),?_⟩
  change (count f (cj z w * w⁻¹) : ZMod n) = 0
  rw [count_mul f hc (D₂.inv_mem hw),count_cj f hw,count_inv f hw,add_neg_cancel,Int.cast_zero]

end FiniteResidual.Shift
