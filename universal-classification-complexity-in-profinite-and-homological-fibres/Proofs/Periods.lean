module

public import Proofs.Cusp

@[expose] public noncomputable section

namespace ProfiniteFibres.Line

variable {n : ℕ}

def Holds (n : ℕ) (x : ℚ) := Cusp n (some x)
def Period (n : ℕ) (d : ℚ) := ∀ x : ℚ, Holds n x ↔ Holds n (x+d)
def Preserves (n : ℕ) (a b : ℚ) := ∀ x : ℚ, Holds n x ↔ Holds n (a*x + b)

lemma contains (s : Slot n) : Holds n (mark s) := ⟨_,side_inf s⟩

lemma near {x : ℚ} (h : Holds n x) : Near n x := by
  obtain ⟨s,k,h⟩ := close (cusp_fixed h)
  exact ⟨s,k,h.le⟩

lemma period_M (n : ℕ) (k : ℤ) : Period n (k * M n) := by
  intro x
  unfold Holds
  rw [← tr_shift]
  exact ⟨fun h => push_cusp h _,fun h => by simpa using push_cusp h ((tr n ^ k)⁻¹)⟩

lemma Period.sub {d e : ℚ} (hd : Period n d) (he : Period n e) : Period n (d-e) :=
  fun x => (hd x).trans (by simpa [sub_eq_add_neg,add_assoc] using (he (x + (d-e))).symm)

lemma Period.nat {d : ℚ} (hd : Period n d) (k : ℕ) : Period n (k*d) := by
  intro x
  induction k with
  | zero => simp
  | succ k ih => simpa [add_mul,add_assoc] using ih.trans (hd (x+k*d))

lemma gap {x y : ℚ} (h : Holds n x) (g : Holds n y) (ha : 2 < |y-x|) (hb : |y-x| < 8) :
    False := by
  obtain ⟨s,k,hs⟩ := near h
  obtain ⟨t,l,ht⟩ := near g
  rw [abs_le] at hs ht
  rw [abs_lt] at hb
  rw [lt_abs] at ha
  have he : |(tag s k:ℚ) - tag t l| < 1 := by rw [abs_lt]; constructor <;> linarith
  have he' : |tag s k - tag t l| < 1 := by exact_mod_cast he
  have he'' : tag s k = tag t l := by rw [abs_lt] at he'; omega
  rw [he''] at hs; rcases ha with h|h <;> linarith

lemma contains_ten (hn : 2 ≤ n) : Holds n 10 := by
  let i : Fin n := ⟨0,by omega⟩
  have he : mark (i,false) = 10 := by norm_num [mark,pos,index,i]
  rw [← he]; exact contains _

lemma contains_twenty (hn : 2 ≤ n) : Holds n 20 := by
  let i : Fin n := ⟨0,by omega⟩
  have he : mark (i,true) = 20 := by norm_num [mark,pos,index,i]
  rw [← he]; exact contains _

lemma contains_forty (hn : 2 ≤ n) : Holds n 40 := by
  let i : Fin n := ⟨1,by omega⟩
  have he : mark (i,false) = 40 := by norm_num [mark,pos,index,i]
  rw [← he]; exact contains _

theorem min_step (hn : 2 ≤ n) {d : ℚ} (h : Period n d) (hd : d ≠ 0) : 1 < |d| := by
  by_contra! hsmall
  have hp := abs_pos.mpr hd
  let k := ⌈3/|d|⌉₊
  have hl : 3 ≤ k * |d| := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hu : (k:ℚ) < 3/|d| + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu' : k * |d| < 3 + |d| := by
    have := mul_lt_mul_of_pos_right hu hp
    rwa [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at this
  have hx := contains_ten hn
  apply gap hx ((h.nat k 10).mp hx) <;> rw [add_sub_cancel_left,abs_mul,abs_of_nonneg
    (Nat.cast_nonneg _)] <;> linarith

variable {a b d : ℚ}

lemma Preserves.inv (ha : a ≠ 0) (h : Preserves n a b) :
    Preserves n a⁻¹ (-b/a) := by
  intro x
  have he : a*(a⁻¹*x + -b/a)+b=x := by field_simp; ring
  simpa only [he] using (h (a⁻¹*x + -b/a)).symm

lemma Preserves.scale (ha : a ≠ 0) (h : Preserves n a b) (hd : Period n d) :
    Period n (a*d) := by
  intro y
  let x := (y-b)/a
  have he : a*x+b=y := by dsimp [x]; field_simp; ring
  have hg : a*(x+d)+b=y+a*d := by rw [mul_add,add_right_comm,he]
  simpa only [he,hg] using (h x).symm.trans ((hd x).trans (h (x+d)))

lemma Preserves.large (hn : 2 ≤ n) (ha : a ≠ 0) (h : Preserves n a b) : 1 ≤ |a| := by
  by_contra! he
  have hp := M_pos n
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hp) he
  have hd : Period n (a^k*M n) := by
    clear hk
    induction k with
    | zero => simpa using (period_M n 1)
    | succ k ih => rw [pow_succ',mul_assoc]; exact h.scale ha ih
  have hh := min_step hn hd (mul_ne_zero (pow_ne_zero _ ha) hp.ne')
  rw [abs_mul,abs_pow,abs_of_pos hp] at hh
  exact (not_lt.mpr hh.le) (by rwa [← one_div,lt_div_iff₀ hp] at hk)

end ProfiniteFibres.Line
