module

public import Proofs.Periods

@[expose] public noncomputable section

namespace ProfiniteFibres.Line

variable {n : ℕ}

lemma step {x : ℚ} (h : Holds n x) (g : Holds n (x+10)) : ∃ k : ℤ, |x - (10 + k*M n)| ≤ 1 := by
  obtain ⟨s,k,hs⟩ := near h
  obtain ⟨t,l,ht⟩ := near g
  have he : |(tag t l:ℚ) - (tag s k + 1)| < 1 := by
    rw [abs_le] at hs ht
    rw [abs_lt]; constructor <;> linarith
  have he' : |tag t l - (tag s k + 1)| < 1 := by exact_mod_cast he
  have e := (unique_step s t k l (by rw [abs_lt] at he'; omega)).1
  refine ⟨k,?_⟩
  rw [tag_eq,mark,e,Int.cast_one,mul_one] at hs
  exact hs

lemma no_reflection (hn : 2 ≤ n) (b : ℚ) (h : Preserves n (-1) b) : False := by
  have h₁ : Holds n (b-20) := by simpa [sub_eq_add_neg,add_comm] using (h 20).mp (contains_twenty hn)
  have h₂ : Holds n (b-20+10) := by
    rw [show b-20+10 = -1*10+b by ring]
    exact (h 10).mp (contains_ten hn)
  obtain ⟨k,hk⟩ := step h₁ h₂
  have h₃ := (h 40).mp (contains_forty hn)
  obtain ⟨s,l,hs⟩ := near h₃
  have he : 10*(tag s (l-k):ℚ) = 10*tag s l - k*M n := by
    rw [tag_eq,tag_eq,Int.cast_sub]; ring
  have hh : |(tag s (l-k):ℚ) - -1| < 1 := by
    rw [abs_le] at hk hs
    rw [abs_lt]; constructor <;> linarith
  have hh' : |tag s (l-k) - -1| < 1 := by exact_mod_cast hh
  rw [abs_lt] at hh'
  exact no_last s (l-k) (by omega)

lemma only_translations (hn : 2 ≤ n) {a b : ℚ} (ha : a ≠ 0) (h : Preserves n a b) :
    a = 1 ∧ ∃ k : ℤ, b = k*M n := by
  have hl := h.large hn ha
  have hu := (h.inv ha).large hn (inv_ne_zero ha)
  rw [abs_inv,one_le_inv₀ (abs_pos.mpr ha)] at hu
  rcases (abs_eq zero_le_one).mp (le_antisymm hu hl) with rfl | rfl
  · have hb : Period n b := by simpa [Preserves,Period] using h
    obtain ⟨k,hk⟩ := step ((hb 10).mp (contains_ten hn)) (by
      rw [show (10:ℚ)+b+10=20+b by ring]; exact (hb 20).mp (contains_twenty hn))
    refine ⟨rfl,k,?_⟩
    by_contra he
    have := min_step hn (hb.sub (period_M n k)) (sub_ne_zero.mpr he)
    rw [abs_le] at hk; rw [lt_abs] at this
    rcases this with h|h <;> linarith
  · exact (no_reflection hn b h).elim

end ProfiniteFibres.Line
