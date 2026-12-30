module

public import Proofs.Toggles

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street Filter

variable {ι H : Type} [Group H] (b : ι → H) [Fintype ι] [Nonempty ι]
variable (α : Type) [Fintype α] [Nonempty α]

lemma travel_speed_lower {c : ℝ} (h : ∀ n : ℕ,
    c ≤ lazy α ι * (1 - 2/(Fintype.card α:ℝ) * (lazy α ι * green (plan α ι) (jump b) n 1))) :
    c ≤ rate (act b (unitBit (α := α))) := by
  apply ge_of_tendsto (rate_limit _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (travel_credit b α n)
  refine total_lower b α (by simp [credit]) c ?_ _ _
  intro N
  refine (h N).trans_eq ?_
  have eq (k : ℕ) : credit α (k+1) - credit α k = 1 - 2/(Fintype.card α:ℝ)*k := by
    rw [credit_succ]; ring
  rw [← dwell_linear]
  simp only [dwell,eq,Trial.avg_sub,Trial.avg_mul,Trial.avg_const]

abbrev Bank (m : ℕ) := Fin (256*m*m)
variable (m : ℕ) [NeZero m]
lemma bank_lazy : lazy (Bank m) (Dir m) = m/(m+1:ℝ) := by
  have pm := NeZero.pos m
  rw [lazy,degree,dirs,Fintype.card_fin]
  push_cast; field_simp; ring

lemma bank_rate : 1-2/(m:ℝ) ≤ rate (act (grid m) (unitBit (α := Bank m))) := by
  have pm := NeZero.pos m
  have one : (1:ℝ) ≤ m := by exact_mod_cast pm
  apply travel_speed_lower
  intro n
  have h := (green_lazy (Bank m) (grid m) n 1).trans (grid_sum m n)
  rw [bank_lazy] at h ⊢
  have e : 1-(m:ℝ)/(m+1) = 1/(m+1:ℝ) := by field_simp; ring
  rw [e,one_div,inv_mul_le_iff₀ (by positivity)] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m:ℝ)/(m+1)))
      (by positivity : 0 ≤ 2/(Fintype.card (Bank m):ℝ))) _) (by positivity))
  rw [Fintype.card_fin]
  push_cast
  field_simp
  nlinarith

lemma fast {a : ℝ} (ha : a < 1) :
    ∃ (m : ℕ) (_ : NeZero m), a < rate (act (grid m) (unitBit (α := Bank m))) := by
  obtain ⟨k,h⟩ := exists_nat_gt (2/(1-a))
  have p := sub_pos.mpr ha
  have nk : 0 < k := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 2/(1-a)) h)
  let : NeZero k := ⟨nk.ne'⟩
  refine ⟨k,inferInstance,lt_of_lt_of_le ?_ (bank_rate k)⟩
  rw [div_lt_iff₀ p] at h
  rw [lt_sub_comm,div_lt_iff₀ (by positivity)]
  linarith

end Cheeger.Speed.Route
