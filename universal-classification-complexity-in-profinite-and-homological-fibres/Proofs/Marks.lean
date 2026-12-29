module

public import Proofs.Line
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Field.Power

@[expose] public noncomputable section

namespace ProfiniteFibres.Line

abbrev Slot (n : ℕ) := Fin n × Bool

variable {n : ℕ}

def period (n : ℕ) : ℤ := 4*n+1

def index (s : Slot n) : ℤ := 2*s.1.val + if s.2 then 1 else 0

def pos (s : Slot n) : ℤ := if index s = 0 then 1 else 2*index s

def mark (s : Slot n) : ℚ := 10*(pos s:ℚ)

def M (n : ℕ) : ℚ := 10*(period n:ℚ)

theorem M_pos (n : ℕ) : 0 < M n := by unfold M period; push_cast; positivity

theorem bounds (s : Slot n) : 1 ≤ pos s ∧ pos s ≤ period n - 3 := by
  unfold pos index period
  split_ifs <;> omega

theorem mark_bounds (s : Slot n) : 10 ≤ mark s ∧ mark s ≤ M n - 30 := by
  have ha : (1:ℚ) ≤ pos s := by exact_mod_cast (bounds s).1
  have hb : (pos s:ℚ) ≤ period n - 3 := by exact_mod_cast (bounds s).2
  unfold mark M; constructor <;> linarith

theorem pos_inj : Function.Injective (pos (n:=n)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  cases u <;> cases v <;> simp [pos,index] at * <;> split_ifs at he <;> omega

theorem separated {s t : Slot n} (h : s ≠ t) :
    mark s + 10 ≤ mark t ∨ mark t + 10 ≤ mark s := by
  have hne := mt (@pos_inj n s t) h
  have : pos s + 1 ≤ pos t ∨ pos t + 1 ≤ pos s := by omega
  unfold mark
  rcases this with h|h
  · have hh : (pos s:ℚ) + 1 ≤ pos t := by exact_mod_cast h
    left; linarith
  · have hh : (pos t:ℚ) + 1 ≤ pos s := by exact_mod_cast h
    right; linarith

def tag (s : Slot n) (k : ℤ) := pos s + k * period n

def Near (n : ℕ) (x : ℚ) := ∃ s : Slot n, ∃ k : ℤ, |x - 10 * (tag s k:ℚ)| ≤ 1

lemma tag_eq (s : Slot n) (k : ℤ) : 10 * (tag s k:ℚ) = mark s + k*M n := by
  simp [tag,mark,M]; ring

lemma unique_step (s t : Slot n) (k l : ℤ) (h : tag t l = tag s k + 1) :
    pos s = 1 ∧ pos t = 2 ∧ k = l := by
  have hp := bounds s
  have hq := bounds t
  have hM : 0 ≤ period n := by unfold period; omega
  unfold tag at h
  have he : k = l := by
    rcases lt_trichotomy k l with hh | hh | hh
    · have h' := mul_le_mul_of_nonneg_right (show k + 1 ≤ l by omega) hM
      rw [add_mul,one_mul] at h'; omega
    · exact hh
    · have h' := mul_le_mul_of_nonneg_right (show l + 1 ≤ k by omega) hM
      rw [add_mul,one_mul] at h'; omega
  subst l
  unfold pos at *
  split_ifs at * <;> omega

lemma no_last (s : Slot n) (k : ℤ) : tag s k ≠ -1 := by
  have hp := bounds s
  have hM : 0 ≤ period n := by unfold period; omega
  unfold tag
  rcases le_or_gt 0 k with h | h
  · have := mul_nonneg h hM; omega
  · have := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) hM
    rw [neg_one_mul] at this; omega

end ProfiniteFibres.Line
