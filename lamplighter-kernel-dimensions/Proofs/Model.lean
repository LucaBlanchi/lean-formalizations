module

public import Proofs.Deck
public import Proofs.System

@[expose] public noncomputable section

namespace LampKernel.Deck

open Classical Finsupp

variable (b : ℕ → Bool)

/-- Erase the first family of lamps. -/
def strip (x : Deck b) : Deck b := ⟨0,x.a,x.z,x.t⟩

theorem strip_center (x : Deck b) : strip b (center b * x) ≠ strip b x := by
  intro h
  have hh := congrArg Deck.z h
  simp [strip, center] at hh

theorem nonzero_pair (n : ℕ) : lampAt (n+2) + lampAt 0 ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun h (0 : ℤ)
  simp [lampAt, show (n : ℤ)+2 ≠ 0 by omega] at he

theorem strip_right (n : ℕ) (x : Deck b) :
    strip b (right b (n+2) * (right b 0 * x)) ≠ strip b x := by
  intro h
  have hh := congrArg Deck.a h
  simp [strip,right,← add_assoc,nonzero_pair] at hh

theorem strip_center_right (n : ℕ) (x : Deck b) :
    strip b (center b * (right b (n+2) * (right b 0 * x))) ≠ strip b x := by
  intro h
  have hh := congrArg Deck.a h
  simp [strip,right,center,← add_assoc,nonzero_pair] at hh

def model : System (Deck b) where
  l := left b
  l_sq := left_sq b
  ll i j := by ext1 <;> simp [left, add_comm]
  test i g := g.l i = 0
  flip i g := by
    simp [left,lampAt]
    rcases cases_mod_two (g.l i) with h|h <;> simp [h, CharTwo.add_self_eq_zero]
  keep i j g h := by simp [left,lampAt,h.symm]
  a := right b
  t := move b
  c := center b
  bit := b
  t_zero := rfl
  t_add i j := (move_mul b i j).symm
  tl := move_left b
  ta := move_right b
  ac i := (center_comm b _).symm
  la i j := by ext1 <;> simp [left,right]
  lc i := (center_comm b _).symm
  aa := right_sq b
  cc := center_sq b
  twist := twist b
  time := Deck.t
  time_one := rfl
  time_t _ _ := rfl
  time_a i g := by simp [right]
  time_l i g := by simp [left]
  time_c g := by simp [center]
  strip := strip b
  strip_l i g := by simp [strip,left]
  strip_c := strip_center b
  strip_u := strip_right b
  strip_cu := strip_center_right b

end LampKernel.Deck
