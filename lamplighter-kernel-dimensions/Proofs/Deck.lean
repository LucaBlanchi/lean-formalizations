module

public import Proofs.Cocycle
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Tactic.Abel

@[expose] public noncomputable section

namespace LampKernel

/-- Two lamp configurations, one central coordinate and a shift. -/
@[ext] structure Deck (b : ℕ → Bool) where
  l : Lamp
  a : Lamp
  z : ZMod 2
  t : ℤ

namespace Deck

variable {b : ℕ → Bool}

instance : One (Deck b) := ⟨⟨0,0,0,0⟩⟩
instance : Mul (Deck b) where
  mul x y := ⟨x.l + shift x.t y.l, x.a + shift x.t y.a,
    x.z + y.z + coc b x.a (shift x.t y.a), x.t + y.t⟩
instance : Inv (Deck b) where
  inv x := ⟨shift (-x.t) x.l, shift (-x.t) x.a, x.z + coc b x.a x.a, -x.t⟩

@[simp] theorem one_l : (1 : Deck b).l = 0 := rfl
@[simp] theorem one_a : (1 : Deck b).a = 0 := rfl
@[simp] theorem one_z : (1 : Deck b).z = 0 := rfl
@[simp] theorem one_t : (1 : Deck b).t = 0 := rfl
@[simp] theorem mul_l (x y : Deck b) : (x*y).l = x.l + shift x.t y.l := rfl
@[simp] theorem mul_a (x y : Deck b) : (x*y).a = x.a + shift x.t y.a := rfl
@[simp] theorem mul_z (x y : Deck b) :
    (x*y).z = x.z + y.z + coc b x.a (shift x.t y.a) := rfl
@[simp] theorem mul_t (x y : Deck b) : (x*y).t = x.t + y.t := rfl

instance : Group (Deck b) := Group.ofLeftAxioms
  (by
    intro x y w
    ext1 <;> simp only [mul_l,mul_a,mul_z,mul_t,shift_add,coc_add_left,coc_add_right]
    · rw [shift_shift, add_assoc]
    · rw [shift_shift, add_assoc]
    · rw [← shift_shift, coc_shift]
      abel
    · exact add_assoc ..)
  (by intro x; ext1 <;> simp)
  (by
    intro x
    change (⟨shift (-x.t) x.l,shift (-x.t) x.a,x.z + coc b x.a x.a,-x.t⟩ : Deck b) * x = 1
    ext1 <;> simp [coc_shift]
    rw [add_right_comm x.z (coc b x.a x.a) x.z, CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero])

variable (b)

def left (i : ℤ) : Deck b := ⟨lampAt i,0,0,0⟩
def right (i : ℤ) : Deck b := ⟨0,lampAt i,0,0⟩
def move (i : ℤ) : Deck b := ⟨0,0,0,i⟩
def center : Deck b := ⟨0,0,1,0⟩

theorem center_ne_one : center b ≠ 1 :=
  fun h => one_ne_zero (show (1 : ZMod 2) = 0 from congrArg Deck.z h)
theorem center_sq : center b * center b = 1 := by
  ext1 <;> simp [center, CharTwo.add_self_eq_zero]
theorem center_comm (g : Deck b) : center b * g = g * center b := by
  ext1 <;> simp [center, add_comm]
theorem left_sq (i : ℤ) : left b i * left b i = 1 := by ext1 <;> simp [left]
theorem right_sq (i : ℤ) : right b i * right b i = 1 := by ext1 <;> simp [right]
theorem move_mul (i j : ℤ) : move b i * move b j = move b (i+j) := by
  ext1 <;> simp [move]
theorem move_left (i j : ℤ) : move b i * left b j = left b (i+j) * move b i := by
  ext1 <;> simp [left, move, shift_lamp]
theorem move_right (i j : ℤ) : move b i * right b j = right b (i+j) * move b i := by
  ext1 <;> simp [right, move, shift_lamp]

theorem right_twist (i : ℤ) :
    (right b i * right b 0) * (right b i * right b 0) =
    ⟨0,0,coc b (lampAt i) (lampAt 0) + coc b (lampAt 0) (lampAt i),0⟩ := by
  ext1 <;> simp [right, coc_add_left, coc_add_right, CharTwo.add_self_eq_zero]
  exact add_comm ..

theorem twist (n : ℕ) :
    (right b (n+2) * right b 0) * (right b (n+2) * right b 0) =
    if b n then 1 else center b := by
  rw [right_twist, twist_coeff]
  split <;> rfl

theorem center_word :
    (right b 0 * right b 1) * (right b 0 * right b 1) = center b := by
  ext1 <;> simp [right, center, coc_add_left, coc_add_right,
    CharTwo.add_self_eq_zero, coc_lamp, coeff]

theorem central_extension : CentralExtension (Deck b) := by
  refine ⟨center b, fun x => (x.l,x.a,x.t), center_ne_one b, center_sq b, center_comm b,
    ?_, fun _ _ => rfl, ?_⟩
  · rintro ⟨x,y,t⟩
    exact ⟨⟨x,y,0,t⟩,rfl⟩
  · rintro ⟨x,y,z,t⟩
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rcases cases_mod_two z with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (h|h) <;> rw [h] <;> rfl

end Deck
end LampKernel
