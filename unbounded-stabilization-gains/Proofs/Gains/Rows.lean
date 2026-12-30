module

public import Proofs.Gains.Mark
import Mathlib.Tactic.Linarith

/-! On a clean block the four rows close among themselves. Negative
off-diagonal entries go from heavier coordinates to lighter ones. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i e g : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v : Coord} {z : Mask}

def mark (z : Mask) (i : ℕ) : ℤ := if i ∈ z then 1 else 0
@[simp] lemma mark_one : mark z i = 1 ↔ i ∈ z := by simp [mark]
@[simp] lemma mark_zero : mark z i = 0 ↔ i ∉ z := by simp [mark]
lemma mark_bounds (z : Mask) (i : ℕ) : 0 ≤ mark z i ∧ mark z i ≤ 1 := by
  unfold mark;split <;> omega

def Local (c : Coding b a j) (z : Mask) := Path a z ∧ Small b (c.lab z)

lemma local_empty (c : Coding b a j) : Local c ∅ :=
  ⟨empty _ le_rfl,by simp [Small,c.empty,Board.weight]⟩

namespace Reps
variable (r : Reps c)

lemma row (h : u ∈ b.actors) (t : u ∉ r.touched) (p : Local c z) :
    bit (c.lab z) u = ∑ v ∈ b.actors, mark z (r.id v)*c.col (r.id v) u := by
  rw [←c.columns p.1]
  calc
    _ = ∑ e ∈ z ∩ r.selected, c.col e u := by
      refine (sum_subset inter_subset_left ?_).symm
      intro e he n
      exact r.outside_zero h t p.1 p.2 he (fun v => n (mem_inter.mpr ⟨he,v⟩))
    _ = ∑ e ∈ r.selected, mark z e*c.col e u := by
      simp only [mark,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,inter_comm]
    _ = _ := sum_image r.inj

lemma balance (h : u ∈ b.actors) (t : u ∉ r.touched) (p : Local c z) :
    mark z (r.id u) = bit (c.lab z) u +
      ∑ v ∈ (b.actors).erase u, mark z (r.id v)*(-c.col (r.id v) u) := by
  rw [r.row h t p,←add_sum_erase _ _ h,(r.rep h).one,mul_one]
  simp only [mul_neg,sum_neg_distrib];ring

lemma nonneg (h : v ∈ (b.actors).erase u) :
    0 ≤ mark z (r.id v)*(-c.col (r.id v) u) :=
  mul_nonneg (mark_bounds _ _).1 (neg_nonneg.mpr
    ((r.rep (mem_erase.mp h).2).nonpos (mem_erase.mp h).1.symm))

lemma forced (h : u ∈ b.actors) (t : u ∉ r.touched) (p : Local c z) (m : u ∈ c.lab z) :
    r.id u ∈ z := by
  have f := r.balance h t p
  have l := sum_nonneg (s:=(b.actors).erase u) (f:=fun v => mark z (r.id v)*(-c.col (r.id v) u))
    (fun _ hx => r.nonneg hx)
  rw [bit_mem m] at f
  exact mark_one.mp (by have := (mark_bounds z (r.id u)).2;linarith)

lemma crossing (h : u ∈ b.actors) (t : u ∉ r.touched) (k : v ∈ b.actors) (s : v ∉ r.touched)
    (diff : u.1 ≠ v.1) : c.col (r.id v) u = 0 := by
  have d : u ≠ v := fun e => diff (congrArg Prod.fst e)
  have f := b.pair _ h _ k (Or.inl diff)
  obtain ⟨z,p,l⟩ := c.onto f
  have y : Local c z := ⟨p,by rw [l];exact small_of_card f (by simp [d])⟩
  have hu : u ∈ c.lab z := by simp [l]
  have hv : v ∈ c.lab z := by simp [l]
  have g := r.balance h t y
  have r₀ := single_le_sum (f:=fun w => mark z (r.id w)*(-c.col (r.id w) u))
    (fun _ hz => r.nonneg hz) (mem_erase.mpr ⟨d.symm,k⟩)
  rw [mark_one.mpr (r.forced k s y hv),one_mul] at r₀
  rw [mark_one.mpr (r.forced h t y hu),bit_mem hu] at g
  have := (r.rep k).nonpos d
  linarith

lemma autonomous (h : u.1 ∈ r.good) (k : v ∈ b.actors)
    (diff : u.1 ≠ v.1) : c.col (r.id v) u = 0 := by
  have a : u ∈ b.actors := b.incl (mem_axes.mpr (r.good_sub h))
  by_cases t : v ∈ r.touched
  · by_contra! e
    exact r.clean h (mem_union_right _ (mem_biUnion.mpr ⟨v,t,mem_filter.mpr ⟨a,e⟩⟩))
  exact r.crossing a (r.untouched h) k t diff

end Reps
end ChainLengths.Gains
