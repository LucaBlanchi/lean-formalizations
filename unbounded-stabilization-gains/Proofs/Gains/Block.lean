module

public import Proofs.Gains.Rows
import Mathlib.Tactic.Linarith

/-! Mask entries in a clean block depend linearly on its label. This
only requires small labels and therefore costs no extra restrictions. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i e : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v : Coord} {z y x w : Mask}

namespace Reps
variable (r : Reps c)

def group (i : ℕ) := (axes {i}).image r.id
def mask (i : ℕ) (z : Mask) := z ∩ r.group i

lemma in_group (r : Reps c) (u : Coord) : r.id u ∈ r.group u.1 :=
  mem_image.mpr ⟨u,by simp,rfl⟩

lemma axis (l : i ∈ r.good) (h : u.1 = i) : u ∈ b.actors :=
  b.incl (mem_axes.mpr (h.symm ▸ r.good_sub l))

lemma group_of (l : i ∈ r.good) (h : e ∈ r.group i) :
    ∃ u, u.1 = i ∧ u ∈ b.actors ∧ r.id u = e := by
  obtain ⟨u,m,t⟩ := mem_image.mp h
  have f : u.1 = i := by simpa using m
  exact ⟨u,f,r.axis l f,t⟩

lemma group_disjoint (l : i ∈ r.good) {k : ℕ} (h : k ∈ r.good) (d : i ≠ k) :
    Disjoint (r.group i) (r.group k) := by
  refine disjoint_left.mpr fun e p q => ?_
  obtain ⟨u,a₁,a₂,rfl⟩ := r.group_of l p
  obtain ⟨v,b₁,b₂,t⟩ := r.group_of h q
  exact d (a₁.symm.trans ((congrArg Prod.fst (r.inj a₂ b₂ t.symm)).trans b₁))

lemma linear (l : i ∈ r.good) (p : Local c z) (q : Local c y) (m : Local c x) (t : Local c w)
    (h : ∀ u : Coord, u.1 = i →
      bit (c.lab z) u + bit (c.lab y) u = bit (c.lab x) u + bit (c.lab w) u) :
    ∀ u : Coord, u.1 = i → mark z (r.id u) + mark y (r.id u) =
      mark x (r.id u) + mark w (r.id u) := by
  intro u hu
  generalize he : b.R*b.M - b.P u = k
  induction k using Nat.strong_induction_on generalizing u with
  | h k ih =>
    have a₀ := r.axis l hu
    have g : u.1 ∈ r.good := hu.symm ▸ l
    have a₁ := r.untouched g
    rw [r.balance a₀ a₁ p,r.balance a₀ a₁ q,r.balance a₀ a₁ m,r.balance a₀ a₁ t,
      add_add_add_comm,h u hu,add_add_add_comm (bit _ _) (∑ _ ∈ _, _) (bit _ _),
      ←sum_add_distrib,←sum_add_distrib]
    congr 1
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨d,a₂⟩ := mem_erase.mp hv
    rw [←add_mul,←add_mul]
    by_cases zero : c.col (r.id v) u = 0
    · simp [zero]
    have same : v.1 = i := by
      by_contra! diff
      exact zero (r.autonomous g a₂ (by omega))
    have less := (r.rep a₂).lt (lt_of_le_of_ne ((r.rep a₂).nonpos d.symm) zero)
    have := (b.bounds _ a₂).2
    rw [ih _ (show b.R*b.M - b.P v < k by omega) v same rfl]

lemma same (l : i ∈ r.good) (p : Local c z) (q : Local c y)
    (h : ∀ u : Coord, u.1 = i → (u ∈ c.lab z ↔ u ∈ c.lab y)) :
    r.mask i z = r.mask i y := by
  have f := r.linear l p (local_empty c) q (local_empty c)
    (fun u hu => by simp [bit,h u hu])
  ext e
  simp only [mask,mem_inter]
  by_cases a : e ∈ r.group i
  · obtain ⟨u,hu,_,rfl⟩ := r.group_of l a
    have t := add_right_cancel (f u hu)
    simp only [←mark_one,t]
  simp [a]

lemma blank (l : i ∈ r.good) (p : Local c z)
    (h : ∀ u : Coord, u.1 = i → u ∉ c.lab z) : r.mask i z = ∅ := by
  have f := r.same l p (local_empty c) (fun u hu => by simp [h u hu,c.empty])
  simpa [mask] using f

lemma recover (l : i ∈ r.good) (p : Local c z) (q : Local c y)
    (h : r.mask i z = r.mask i y) (v : u.1 = i) :
    bit (c.lab z) u = bit (c.lab y) u := by
  have a₀ := r.axis l v
  have g : u.1 ∈ r.good := v.symm ▸ l
  have a₁ := r.untouched g
  rw [r.row a₀ a₁ p,r.row a₀ a₁ q]
  refine sum_congr rfl fun t ht => ?_
  by_cases same : t.1 = i
  · have m : r.id t ∈ r.group i := same ▸ r.in_group t
    have eq : r.id t ∈ z ↔ r.id t ∈ y := by
      simpa [mask,m] using (show r.id t ∈ r.mask i z ↔ r.id t ∈ r.mask i y by rw [h])
    simp [mark,eq]
  rw [r.autonomous g ht (by omega),mul_zero,mul_zero]

end Reps
end ChainLengths.Gains
