module

public import Proofs.BiasMain
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ} {Q : Mat ι}

abbrev K := ZMod 41
abbrev J := Option K
instance prime41 : Fact (Nat.Prime 41) := ⟨by decide⟩
theorem field_card : Fintype.card K = 41 := ZMod.card _
theorem order : Fintype.card J = 42 := by rw [Fintype.card_option,field_card]
theorem char_ne : ringChar K ≠ 2 := by rw [ZMod.ringChar_zmod_n];decide

def χ (x : K) : ℂ := quadraticChar K x

theorem χ_zero : χ 0 = 0 := by simp [χ]
theorem χ_sq {x : K} (h : x ≠ 0) : χ x ^ 2 = 1 := by
  unfold χ;exact_mod_cast quadraticChar_sq_one h

theorem χ_dichotomy {x : K} (h : x ≠ 0) : χ x = 1 ∨ χ x = -1 := by
  unfold χ;exact_mod_cast quadraticChar_dichotomy h

theorem χ_conj (x : K) : conj (χ x) = χ x := by simp [χ]

theorem χ_neg (x : K) : χ (-x) = χ x := by
  have he : quadraticChar K (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr ⟨9,by decide⟩
  rw [χ,χ,←neg_one_mul,map_mul,he,one_mul]

theorem χ_mul (x y : K) : χ (x*y) = χ x*χ y := by simp [χ,map_mul]

theorem χ_sum : ∑ x, χ x = 0 := by
  unfold χ
  exact_mod_cast quadraticChar_sum_zero char_ne

theorem χ_shift (u : K) : ∑ x, χ (x-u) = 0 := (Equiv.sum_comp (Equiv.subRight u) χ).trans χ_sum

theorem correlation {u v : K} (hne : u ≠ v) :
    ∑ x, χ (x-u)*χ (x-v) = -1 := by
  let S := (univ : Finset K).erase v
  let T := (univ : Finset K).erase 1
  let h (x : K) := (x-u)/(x-v)
  let g (t : K) := (t*v-u)/(t-1)
  have hh (x : K) (hx : x ≠ v) : h x ≠ 1 := by
    intro he
    unfold h at he
    rw [div_eq_iff (sub_ne_zero.mpr hx),one_mul] at he
    exact hne (sub_right_inj.mp he)
  have hg (t : K) (ht : t ≠ 1) : g t ≠ v := by
    intro he
    unfold g at he
    rw [div_eq_iff (sub_ne_zero.mpr ht)] at he
    apply hne
    linear_combination -he
  have he : ∑ x ∈ S, χ (x-u)*χ (x-v) = ∑ t ∈ T, χ t := by
    refine sum_bij' (fun x _ => h x) (fun t _ => g t)
      (fun x hx => mem_erase.mpr ⟨hh x (mem_erase.mp hx).1,mem_univ _⟩)
      (fun t ht => mem_erase.mpr ⟨hg t (mem_erase.mp ht).1,mem_univ _⟩) ?_ ?_ ?_
    · intro x hx
      have ha := (mem_erase.mp hx).1
      unfold g
      rw [div_eq_iff (sub_ne_zero.mpr (hh _ ha))]
      unfold h
      have := sub_ne_zero.mpr ha
      field_simp;ring
    · intro t ht
      have ha := (mem_erase.mp ht).1
      unfold h
      rw [div_eq_iff (sub_ne_zero.mpr (hg _ ha))]
      unfold g
      have := sub_ne_zero.mpr ha
      field_simp;ring
    intro x hx
    have hu := sub_ne_zero.mpr (mem_erase.mp hx).1
    have hh' : x-u=h x*(x-v) := (div_mul_cancel₀ _ hu).symm
    rw [hh',χ_mul,mul_assoc,←sq,χ_sq hu,mul_one]
  rw [←add_sum_erase _ _ (mem_univ v),sub_self,χ_zero,mul_zero,zero_add]
  have hc := χ_sum
  rw [←add_sum_erase _ _ (mem_univ 1),show χ 1=1 by simp [χ]] at hc
  exact he.trans (eq_neg_of_add_eq_zero_right hc)


end Paley

end ManovaMoments
