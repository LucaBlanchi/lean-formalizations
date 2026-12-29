module

public import Proofs.Chain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Running maxima and logarithmic growth bound the number of distinct normalized entries. -/
@[expose] public section
namespace AMC
open Finset
noncomputable section

def high (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => max 2 (a 0)
  | n+1 => max (high a n) (a (n+1))

def lg (n : ℕ) : ℝ := Real.logb 2 n

def scale (a : ℕ → ℕ) (i : ℕ) : ℝ := lg (a i) / (2 : ℝ)^i

def mass (a : ℕ → ℕ) := scale (high a)

def values (a : ℕ → ℕ) (r : ℕ) : Finset ℝ :=
  (range (r+1)).image (scale a)

variable {a : ℕ → ℕ} {r i j k : ℕ}

theorem lg_pos (h : 1 < i) : 0 < lg i :=
  Real.logb_pos (by norm_num) (by exact_mod_cast h)

theorem lg_nonneg (h : 0 < i) : 0 ≤ lg i :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

theorem lg_mono (h : 0 < i) (hij : i ≤ j) : lg i ≤ lg j :=
  Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hij)

theorem lg_pow (i j : ℕ) : lg (i^j) = j * lg i := by
  rw [lg,lg,Nat.cast_pow,Real.logb_pow]

theorem lg_prod (hi : 0 < i) (hj : 0 < j) : lg (i*j) = lg i + lg j := by
  rw [lg,lg,lg,Nat.cast_mul,Real.logb_mul (by positivity) (by positivity)]

@[simp] theorem lg_one : lg 1 = 0 := by simp [lg]
@[simp] theorem lg_two : lg 2 = 1 := by norm_num [lg,Real.logb_self_eq_one]

theorem high_two (a : ℕ → ℕ) (i : ℕ) : 2 ≤ high a i := by
  induction i with
  | zero => exact le_max_left _ _
  | succ i ih => exact ih.trans (le_max_left _ _)

theorem le_high (h : i ≤ j) : a i ≤ high a j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    rw [this,high]
    exact le_max_right _ _
  | succ j ih =>
    rw [high]
    by_cases e : i = j+1
    · exact e.symm ▸ le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

theorem Chain.step (h : Chain a r) (hi : i < r) : high a (i+1) ≤ high a i ^ 2 := by
  obtain ⟨j,hj,k,hk,e⟩ := h.2 i hi
  have hp := high_two a i
  have hm := Nat.mul_le_mul_right (high a i) hp
  rw [high,sq]
  refine max_le (by omega) ?_
  rcases e with e|e
  · have := le_high (a:=a) hj
    have := le_high (a:=a) hk
    omega
  rw [e]
  exact Nat.mul_le_mul (le_high hj) (le_high hk)

theorem Chain.high_one (h : Chain a r) (hi : 1 ≤ r) : high a 1 = 2 := by
  obtain ⟨j,hj,k,hk,e⟩ := h.2 0 hi
  simp [Nat.eq_zero_of_le_zero hj,Nat.eq_zero_of_le_zero hk,h.1] at e
  change max (high a 0) (a 1) = 2
  rw [high,h.1]
  omega

theorem Chain.step2 (h : Chain a r) (hi : i < r) (hp : 0 < i)
    (ne : a (i+1) ≠ a i ^ 2) : high a (i+1) ≤ high a (i-1) ^ 3 := by
  obtain ⟨j,hj,k,hk,e⟩ := h.2 i hi
  have hs := h.step (show i-1 < r by omega)
  rw [Nat.sub_add_cancel hp] at hs
  have hb := high_two a (i-1)
  have hc := Nat.mul_le_mul_left (high a (i-1)^2) hb
  have hj' := (le_high (a:=a) hj).trans hs
  have hk' := (le_high (a:=a) hk).trans hs
  rw [high,pow_succ]
  refine max_le (by omega) ?_
  rcases e with e|e
  · omega
  have hsmall : j ≤ i-1 ∨ k ≤ i-1 := by
    by_contra! hc
    exact ne (by rw [e, show j = i by omega, show k = i by omega, sq])
  rw [e]
  rcases hsmall with hh|hh
  · rw [mul_comm (a j)]
    exact Nat.mul_le_mul hk' (le_high hh)
  · exact Nat.mul_le_mul hj' (le_high hh)

theorem Chain.mass_step (h : Chain a r) (hi : i < r) :
    mass a (i+1) ≤ mass a i := by
  have hs := lg_mono ((by decide : 0 < 2).trans_le (high_two a _)) (h.step hi)
  rw [lg_pow,Nat.cast_ofNat] at hs
  unfold mass scale
  rw [pow_succ]
  field_simp
  linarith

theorem Chain.mass_step2 (h : Chain a r) (hi : i < r) (ne : a (i+1) ≠ a i^2) :
    4 * mass a (i+1) ≤ 3 * mass a (i-1) := by
  by_cases hp : i = 0
  · subst i; unfold mass scale; rw [h.high_one hi]; norm_num [high,h.1]
  have hs := lg_mono ((by decide : 0 < 2).trans_le (high_two a _)) (h.step2 hi (by omega) ne)
  rw [lg_pow,Nat.cast_ofNat] at hs
  have eq : (2:ℝ)^(i+1) = 2^(i-1)*4 := by
    rw [show i+1 = (i-1)+2 by omega, pow_add]
    norm_num
  unfold mass scale
  rw [eq]
  field_simp
  linarith

theorem Chain.mass_mono (h : Chain a r) (hij : i ≤ j) (hj : j ≤ r) :
    mass a j ≤ mass a i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (h.mass_step hj).trans (ih (by omega))

theorem Chain.unit (h : Chain a r) (hi : i ≤ r) : scale a i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨by exact div_nonneg (lg_nonneg (h.pos hi)) (by positivity), ?_⟩
  calc
    scale a i ≤ mass a i := by
      exact div_le_div_of_nonneg_right (lg_mono (h.pos hi) (le_high le_rfl)) (by positivity)
    _ ≤ mass a 0 := h.mass_mono (Nat.zero_le _) hi
    _ = 1 := by simp [mass, scale, high, h.1]

theorem Chain.count (h : Chain a r) {δ : ℝ} (hd : 0 < δ) (hend : δ ≤ scale a r)
    (hi : i ≤ r) :
    ((values a i).card : ℝ) * δ ≤ δ + 4*((1 - mass a i) + (1 - mass a (i-1))) := by
  induction i with
  | zero => simp [values, mass, high, scale, h.1]
  | succ i ih =>
    have prev := ih (by omega)
    rw [Nat.add_sub_cancel]
    have einsert : values a (i+1) = insert (scale a (i+1)) (values a i) := by
      unfold values
      rw [range_add_one, image_insert]
    by_cases ne : a (i+1) = a i^2
    · have eq : scale a (i+1) = scale a i := by
        unfold scale
        rw [ne,lg_pow,pow_succ]
        push_cast
        ring
      have mem : scale a i ∈ values a i :=
        mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
      rw [einsert, eq, insert_eq_of_mem mem]
      linarith [h.mass_mono (show i-1 ≤ i+1 by omega) hi]
    have hv : δ ≤ mass a (i-1) := by
      have bound : scale a r ≤ mass a r :=
        div_le_div_of_nonneg_right (lg_mono (h.pos le_rfl) (le_high le_rfl)) (by positivity)
      exact hend.trans (bound.trans (h.mass_mono (by omega) le_rfl))
    have hc : ((values a (i+1)).card : ℝ) ≤ ((values a i).card : ℝ) + 1 := by
      rw [einsert]
      exact_mod_cast card_insert_le _ _
    linarith [mul_le_mul_of_nonneg_right hc hd.le, h.mass_step2 hi ne]

theorem Chain.vector (h : Chain a r) {δ : ℝ} (hd : 0 < δ) (hend : δ ≤ scale a r)
    {B : ℕ} (hb : δ+8 < B*δ) :
    ∃ v : Fin B → ℝ, v ∈ Set.Icc 0 1 ∧ ∀ i ≤ r, ∃ t, v t = scale a i := by
  have hc : (values a r).card ≤ B := by
    have hv := h.count hd hend le_rfl
    have pos (j : ℕ) : 0 ≤ mass a j := div_nonneg (lg_nonneg ((by decide : 0 < 2).trans_le (high_two a j))) (by positivity)
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ hd
    linarith [pos r, pos (r-1)]
  let E := (values a r).equivFin
  let v : Fin B → ℝ := fun t => if lt : t.val < (values a r).card
    then (E.symm ⟨t.val, lt⟩).val else 0
  have good (t : Fin B) : v t ∈ Set.Icc (0 : ℝ) 1 := by
    unfold v
    split
    · rename_i ht
      have hm := (E.symm ⟨t.val, ht⟩).property
      obtain ⟨i, hi, he⟩ := mem_image.mp hm
      rw [← he]
      exact h.unit (Nat.le_of_lt_succ (mem_range.mp hi))
    · exact ⟨le_rfl, zero_le_one⟩
  refine ⟨v, ⟨fun t => (good t).1, fun t => (good t).2⟩, ?_⟩
  intro i hi
  have mem : scale a i ∈ values a r :=
    mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
  let x : ↥(values a r) := ⟨scale a i, mem⟩
  refine ⟨(E x).castLE hc, ?_⟩
  change (if lt : (E x).val < (values a r).card then
    (E.symm ⟨(E x).val, lt⟩).val else 0) = scale a i
  rw [dite_eq_left (E x).isLt, Fin.eta, E.symm_apply_apply]

end
end AMC
