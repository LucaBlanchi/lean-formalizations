module

public import Proofs.Deck

@[expose] public noncomputable section

namespace LampKernel

open Classical Finsupp

abbrev F := FreeGroup (Fin 3)

def fT : F := FreeGroup.of 2
def fL (i : ℤ) : F := fT ^ i * FreeGroup.of 0 * (fT ^ i)⁻¹
def fA (i : ℤ) : F := fT ^ i * FreeGroup.of 1 * (fT ^ i)⁻¹
def fC : F := fA 0 * fA 1 * (fA 0)⁻¹ * (fA 1)⁻¹

namespace Deck

variable (b : ℕ → Bool)

def quotient : F →* Deck b :=
  FreeGroup.lift fun i : Fin 3 => if i = 0 then left b 0 else if i = 1 then right b 0 else move b 1

@[simp] theorem eval_zero : quotient b (FreeGroup.of 0) = left b 0 := by
  rw [quotient, FreeGroup.lift_apply_of]; rfl

@[simp] theorem eval_one : quotient b (FreeGroup.of 1) = right b 0 := by
  rw [quotient, FreeGroup.lift_apply_of]; rfl

@[simp] theorem eval_t : quotient b fT = move b 1 := by
  rw [fT, quotient, FreeGroup.lift_apply_of]; rfl

theorem move_inv (i : ℤ) : (move b i)⁻¹ = move b (-i) := by
  apply inv_eq_of_mul_eq_one_left
  rw [move_mul, neg_add_cancel]; rfl

theorem move_pow (i : ℤ) : (move b 1) ^ i = move b i := by
  induction i using Int.induction_on with
  | zero => rw [zpow_zero]; rfl
  | succ i ih => rw [zpow_add, zpow_one, ih, move_mul]
  | pred i ih => rw [zpow_sub, zpow_one, ih, move_inv, move_mul, sub_eq_add_neg]

@[simp] theorem eval_l (i : ℤ) : quotient b (fL i) = left b i := by
  rw [fL, map_mul, map_mul, map_inv, map_zpow, eval_t, move_pow, eval_zero,
    move_left, add_zero, mul_inv_cancel_right]

@[simp] theorem eval_a (i : ℤ) : quotient b (fA i) = right b i := by
  rw [fA, map_mul, map_mul, map_inv, map_zpow, eval_t, move_pow, eval_one,
    move_right, add_zero, mul_inv_cancel_right]

@[simp] theorem eval_c : quotient b fC = center b := by
  simp only [fC, map_mul, map_inv, eval_a, inv_eq_of_mul_eq_one_left (right_sq b _)]
  rw [mul_assoc (right b 0 * right b 1), center_word]

theorem quotient_surjective : Function.Surjective (quotient b) := by
  have hc : center b ∈ (quotient b).range := ⟨fC, eval_c b⟩
  have ht (i : ℤ) : move b i ∈ (quotient b).range :=
    ⟨fT ^ i, by rw [map_zpow, eval_t, move_pow]⟩
  have hl (i : ℤ) : left b i ∈ (quotient b).range := ⟨fL i, eval_l b i⟩
  have ha (i : ℤ) : right b i ∈ (quotient b).range := ⟨fA i, eval_a b i⟩
  rintro ⟨x,y,z,t⟩
  apply MonoidHom.mem_range.mp
  induction x using Finsupp.induction with
  | single_add i u x _ hu ih =>
    obtain rfl := (cases_mod_two u).resolve_left hu
    have e : (⟨single i 1 + x,y,z,t⟩ : Deck b) = left b i * ⟨x,y,z,t⟩ := by
      ext1 <;> simp [left, lampAt]
    rw [e]
    exact (quotient b).range.mul_mem (hl i) ih
  | zero =>
    induction y using Finsupp.induction generalizing z with
    | zero =>
      rcases cases_mod_two z with rfl|rfl
      · exact ht t
      · have e : (⟨0,0,1,t⟩ : Deck b) = center b * move b t := by
          ext1 <;> simp [center, move]
        rw [e]
        exact (quotient b).range.mul_mem hc (ht t)
    | single_add i u y _ hu ih =>
      obtain rfl := (cases_mod_two u).resolve_left hu
      have e : (⟨0,single i 1 + y,z,t⟩ : Deck b) =
          right b i * ⟨0,y,z + coc b (lampAt i) y,t⟩ := by
        ext1 <;> simp [right, lampAt, add_assoc, CharTwo.add_self_eq_zero]
      rw [e]
      exact (quotient b).range.mul_mem (ha i) (ih _)

end Deck
end LampKernel
