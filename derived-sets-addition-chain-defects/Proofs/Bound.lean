module

public import Proofs.Chain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounded defect bounds the number of distinct normalized entries.
We use running maxima, avoiding a sorting step for ordinary chains. -/
@[expose] public section
namespace AdditionDefects

open Finset
noncomputable section

def high (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | n+1 => max (high a n) (a (n+1))

def scale (a : ℕ → ℕ) (i : ℕ) : ℝ := a i / (2 : ℝ)^i

def mass (a : ℕ → ℕ) := scale (high a)

def values (a : ℕ → ℕ) (r : ℕ) : Finset ℝ :=
  (range (r+1)).image (scale a)

variable {s : Bool} {a : ℕ → ℕ} {r i j k : ℕ}

theorem le_high (h : i ≤ j) : a i ≤ high a j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [this, high]
  | succ j ih =>
    rw [high]
    by_cases e : i = j+1
    · exact e.symm ▸ le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

theorem Chain.step (h : Chain s a r) (hi : i < r) : high a (i+1) ≤ 2 * high a i := by
  obtain ⟨j, hj, k, hk, _, e⟩ := h.2 i hi
  rw [high, e, two_mul]
  exact max_le (Nat.le_add_right _ _) (Nat.add_le_add (le_high hj) (le_high hk))

theorem Chain.step2 (h : Chain s a r) (hi : i < r) (ne : a (i+1) ≠ 2*a i) :
    high a (i+1) ≤ 3 * high a (i-1) := by
  obtain ⟨j, hj, k, hk, _, e⟩ := h.2 i hi
  have hp : 0 < i := by
    by_contra! h0
    have ej : j = i := by omega
    have ek : k = i := by omega
    exact ne (by rw [e, ej, ek, two_mul])
  have hs := h.step (show i-1 < r by omega)
  rw [Nat.sub_add_cancel hp] at hs
  have hj' := le_high (a := a) hj
  have hk' := le_high (a := a) hk
  rw [high, e]
  have hsmall : j ≤ i-1 ∨ k ≤ i-1 := by
    by_contra! hc
    exact ne (by rw [e, show j = i by omega, show k = i by omega, two_mul])
  rcases hsmall with hh|hh
  · have := le_high (a := a) hh
    omega
  · have := le_high (a := a) hh
    omega

theorem Chain.mass_step (h : Chain s a r) (hi : i < r) :
    mass a (i+1) ≤ mass a i := by
  unfold mass scale
  rw [pow_succ]
  field_simp
  exact_mod_cast h.step hi

theorem Chain.mass_step2 (h : Chain s a r) (hi : i < r) (ne : a (i+1) ≠ 2*a i) :
    4 * mass a (i+1) ≤ 3 * mass a (i-1) := by
  have hp : 0 < i := by
    by_contra! hi0
    obtain ⟨j, hj, k, hk, _, e⟩ := h.2 i hi
    exact ne (by rw [e, show j = i by omega, show k = i by omega, two_mul])
  have eq : (2:ℝ)^(i+1) = 2^(i-1)*4 := by
    rw [show i+1 = (i-1)+2 by omega, pow_add]
    norm_num
  unfold mass scale
  rw [eq]
  field_simp
  exact_mod_cast h.step2 hi ne

theorem Chain.mass_mono (h : Chain s a r) (hij : i ≤ j) (hj : j ≤ r) :
    mass a j ≤ mass a i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (h.mass_step hj).trans (ih (by omega))

theorem Chain.unit (h : Chain s a r) (hi : i ≤ r) : scale a i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨by unfold scale; positivity, ?_⟩
  calc
    scale a i ≤ mass a i := by
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_high le_rfl)) (by positivity)
    _ ≤ mass a 0 := h.mass_mono (Nat.zero_le _) hi
    _ = 1 := by simp [mass, scale, high, h.1]

theorem Chain.count (h : Chain s a r) {δ : ℝ} (hd : 0 < δ) (hend : δ ≤ scale a r)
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
    by_cases ne : a (i+1) = 2*a i
    · have eq : scale a (i+1) = scale a i := by
        unfold scale
        rw [ne, pow_succ]
        push_cast
        ring
      have mem : scale a i ∈ values a i :=
        mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
      rw [einsert, eq, insert_eq_of_mem mem]
      linarith [h.mass_mono (show i-1 ≤ i+1 by omega) hi]
    have hv : δ ≤ mass a (i-1) := by
      have bound : scale a r ≤ mass a r :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_high le_rfl)) (by positivity)
      exact hend.trans (bound.trans (h.mass_mono (by omega) le_rfl))
    have hc : ((values a (i+1)).card : ℝ) ≤ ((values a i).card : ℝ) + 1 := by
      rw [einsert]
      exact_mod_cast card_insert_le _ _
    linarith [mul_le_mul_of_nonneg_right hc hd.le, h.mass_step2 hi ne]

theorem Chain.vector (h : Chain s a r) {δ : ℝ} (hd : 0 < δ) (hend : δ ≤ scale a r)
    {B : ℕ} (hb : δ+8 < B*δ) :
    ∃ v : Fin B → ℝ, v ∈ Set.Icc 0 1 ∧ ∀ i ≤ r, ∃ t, v t = scale a i := by
  have hc : (values a r).card ≤ B := by
    have hv := h.count hd hend le_rfl
    have pos (j : ℕ) : 0 ≤ mass a j := by unfold mass scale; positivity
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
end AdditionDefects
