module
public import Proofs.Cube
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace Cheeger.Circle
open Finset Classical
variable {θ : ℝ} {n i j : ℕ}

def rule (θ : ℝ) : Code where
  allow d := d ≠ 0 ∧ ∃ z : ℤ, |(d:ℝ)*θ-z| < θ
  sym d := by
    rintro ⟨hne,z,hz⟩
    refine ⟨neg_ne_zero.mpr hne,-z,?_⟩
    rw [Int.cast_neg,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm]; exact hz
  ir h := h.1 rfl

def hit (θ b : ℝ) (i : ℕ) := ∃ z : ℤ, b + z ≤ i*θ ∧ i*θ < b+z+θ

def arc (n : ℕ) (θ b : ℝ) := (range n).filter (hit θ b)

theorem jump (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (b : ℝ) (i : ℕ) :
    (if hit θ b i then (1:ℤ) else 0) = ⌊i*θ-b⌋ - ⌊i*θ-b-θ⌋ := by
  let x := i*θ-b
  have he : hit θ b i ↔ ⌊x-θ⌋ < ⌊x⌋ := by
    constructor
    · rintro ⟨z,hz,h⟩
      exact lt_of_lt_of_le (Int.floor_lt.mpr (show x-θ < (z:ℝ) by dsimp [x]; linarith))
        (Int.le_floor.mpr (by dsimp [x]; linarith))
    intro hl
    have := Int.floor_lt.mp hl
    refine ⟨⌊x⌋,?_,?_⟩ <;> unfold x at * <;> linarith [Int.floor_le (i*θ-b)]
  have l := Int.floor_mono (show x-θ ≤ x by linarith)
  have r := Int.floor_mono (show x-1 ≤ x-θ by linarith)
  rw [Int.floor_sub_one] at r
  change _ = ⌊x⌋ - ⌊x-θ⌋
  rw [he]; split <;> omega

theorem arc_size (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (n : ℕ) (b : ℝ) :
    ((arc n θ b).card : ℤ) = ⌊n*θ-b-θ⌋ - ⌊-b-θ⌋ := by
  induction n with
  | zero => simp [arc]
  | succ n ih =>
    rw [arc,range_add_one,filter_insert]
    have hn : n ∉ (range n).filter (hit θ b) := by simp
    rw [show (↑(n+1) : ℝ)*θ-b-θ = n*θ-b by push_cast; ring]
    have e := jump h0 h1 b n
    unfold arc at ih
    split <;> rename_i h <;> simp only [h,ite_true,ite_false,card_insert_of_notMem hn,
      Nat.cast_add,Nat.cast_one] at * <;> omega

theorem arc_bound (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (n : ℕ) (b : ℝ) :
    (arc n θ b).card ≤ ⌈n*θ⌉₊ := by
  have he := arc_size h0 h1 n b
  have h := Int.floor_mono (show n*θ-b-θ ≤ -b-θ + ⌈n*θ⌉₊ by linarith [Nat.le_ceil (n*θ)])
  rw [Int.floor_add_natCast] at h
  omega

theorem arc_close (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (n : ℕ) :
    n*θ ≤ (arc n θ 0).card + 1 := by
  have e := congrArg (Int.cast (R := ℝ)) (arc_size h0 h1 n 0)
  rw [Int.cast_natCast,Int.cast_sub] at e
  linarith [Int.lt_floor_add_one (n*θ-0-θ),Int.floor_le (-0-θ)]

theorem clique (n : ℕ) (θ b : ℝ) : (rule θ).Clique (arc n θ b) := by
  intro i hi j hj ne
  obtain ⟨x,hx,ex⟩ := (mem_filter.mp hi).2
  obtain ⟨y,hy,ey⟩ := (mem_filter.mp hj).2
  refine ⟨by omega,y-x,?_⟩
  push_cast
  rw [abs_lt]; constructor <;> linarith

end Cheeger.Circle
