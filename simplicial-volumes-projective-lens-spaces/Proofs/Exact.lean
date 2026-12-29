module

public import Proofs.Detection
public import Proofs.Triples

@[expose] public section
namespace CyclicBar

def binary (s : Bool) : F := if s then 1 else 0

theorem flip_binary (s : Bool) : 1 + binary s = binary (!s) := by cases s <;> decide

theorem even_min (k : ℕ) : Minimum (2*(k+1)) (evenTest (m:=2) (k+1)) (2^(k+1)) := by
  refine ⟨⟨projEven binary 1 k,projEven_uniform k,projEven_cycle flip_binary k,
    even_eval k (by decide) (by decide), all_length _ _ _ _⟩,even_coarse _⟩

theorem odd_min (k : ℕ) : Minimum (2*k+1) (oddTest (m:=2) k) (2^k) := by
  refine ⟨?_,odd_coarse (by decide) _⟩
  cases k with
  | zero =>
    refine ⟨[[1]],?_,?_,?_,rfl⟩
    · simp [Uniform]
    · intro f; simp [delta,rest,CharTwo.add_self_eq_zero]
    · decide
  | succ k =>
    refine ⟨projOdd binary 1 k,projOdd_uniform k,projOdd_cycle flip_binary k,?_,?_⟩
    · rw [odd_eval k (by decide) (by decide)]; decide
    · rw [projOdd,List.length_map, all_length]

variable {m : ℕ} [NeZero m]

def half (m : ℕ) : ZMod m := ↑(m/2)
def unit (m : ℕ) (s : Bool) : ZMod m := if s then 1 + half m else 1

theorem half_val : (half m).val = m/2 := by
  unfold half
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by have := NeZero.pos m; omega)]

theorem half_even (hm : 4 ∣ m) : bit (half m) = 0 := by
  rw [bit,half_val,ZMod.natCast_eq_zero_iff]
  omega

omit [NeZero m] in
theorem unit_flip (hm : 4 ∣ m) (s : Bool) : half m + unit m s = unit m (!s) := by
  have h : half m + half m = 0 := by
    rw [half,← Nat.cast_add,show m/2+m/2=m by omega,ZMod.natCast_self]
  cases s <;> simp [unit] <;> grind

theorem lens_min (hm : 4 ∣ m) (k : ℕ) :
    Minimum (2*(k+1)+1) (oddTest (m:=m) (k+1)) (3*2^k) := by
  have := NeZero.pos m
  let _ : Fact (1 < m) := ⟨by omega⟩
  refine ⟨⟨lens (unit m) (half m) k,lens_uniform k,lens_cycle (unit_flip hm) k,
    lens_eval k ?_ ?_ ?_ (half_even hm),lens_length k⟩,lower hm k⟩
  · simp [unit,carry,half_val,ZMod.val_one]; omega
  · have h : (1 : ZMod m).val + (half m).val < m := by rw [ZMod.val_one,half_val]; omega
    rw [show unit m true = 1 + half m from rfl,carry,ZMod.val_add_of_lt h,ZMod.val_one,
      half_val,ite_eq_left_iff]
    omega
  · intro s
    cases s <;> simp [unit,bit_add (show 2∣m by omega),half_even hm]
    all_goals rw [bit,ZMod.val_one,Nat.cast_one]

end CyclicBar
