module

public import Proofs.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A supporting price for extra queries. All separation arguments here
take place in the plane, using only concatenation and integer rounding. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

structure Diagram (D : ℝ → ℝ → Prop) : Prop where
  concat : ∀ {x y u v}, D x y → D u v → D (x+u) (y+v)
  base : ∃ x y,D x y ∧ x < 0
  cut : ∀ {x y}, D x y → x ≤ 0 → y ≤ 0

namespace Diagram

variable {D : ℝ → ℝ → Prop}

theorem scale (h : Diagram D) {x y : ℝ} (hd : D x y) (m : ℕ) (hm : 0 < m) :
    D (m*x) (m*y) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · simpa [hz]
    simpa [add_mul] using h.concat (ih (Nat.pos_of_ne_zero hz)) hd

theorem separate (h : Diagram D) {x y u v : ℝ}
    (l : D x y) (r : D u v) (hx : 0 < x) (hu : u < 0) : y/x ≤ v/u := by
  have hv := h.cut r hu.le
  by_contra! hbad
  have hy : 0 < y := by
    have := (div_nonneg_of_nonpos hv hu.le).trans_lt hbad
    exact (div_pos_iff_of_pos_right hx).mp this
  have hm : 0 < x*v-u*y := by
    rw [lt_div_iff₀ hx,div_mul_eq_mul_div,div_lt_iff_of_neg hu] at hbad
    linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (x*y/(x*v-u*y))
  have nh : 0 < n := by exact_mod_cast (show (0:ℝ) < n from lt_trans (by positivity) hn)
  rw [div_lt_iff₀ hm] at hn
  let m := ⌊(-u*n)/x⌋₊
  have hnU : 0 < -u := neg_pos.mpr hu
  have e1 : (m:ℝ)*x ≤ -u*n := (le_div_iff₀ hx).mp (Nat.floor_le (by positivity))
  have e2 : -u*(n:ℝ) < (m+1)*x := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)
  have he : 0 < (m:ℝ)*y+n*v := by
    apply pos_of_mul_pos_right _ hx.le
    linarith only [hn,mul_lt_mul_of_pos_right e2 hy]
  have mh : 0 < m := by
    by_contra! hm
    rw [Nat.eq_zero_of_le_zero hm] at he
    simp only [Nat.cast_zero,zero_mul,zero_add] at he
    exact he.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hv)
  exact he.not_ge (h.cut (h.concat (h.scale l m mh) (h.scale r n nh)) (by linarith))

theorem support (h : Diagram D) : ∃ s : ℝ, 0 ≤ s ∧ ∀ x y,D x y → y ≤ x*s := by
  let S := {a : ℝ | a = 0 ∨ ∃ x y,D x y ∧ 0 < x ∧ a = y/x}
  have z : 0 ∈ S := Or.inl rfl
  have bound {u v} (r : D u v) (hu : u < 0) : v/u ∈ upperBounds S := by
    rintro a (rfl|⟨x,y,l,hx,rfl⟩)
    · exact div_nonneg_of_nonpos (h.cut r hu.le) hu.le
    exact h.separate l r hx hu
  obtain ⟨u,v,r,hu⟩ := h.base
  have hb : BddAbove S := ⟨_,bound r hu⟩
  refine ⟨sSup S,le_csSup hb z,fun x y l => ?_⟩
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [mul_comm,← le_div_iff_of_neg hx]
    exact csSup_le ⟨_,z⟩ (bound l hx)
  · rw [hx,zero_mul];exact h.cut l hx.le
  rw [mul_comm,← div_le_iff₀ hx]
  exact le_csSup hb (Or.inr ⟨x,y,l,hx,rfl⟩)

end Diagram
end DirectProduct
