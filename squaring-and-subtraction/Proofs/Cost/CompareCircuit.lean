module

public import Proofs.Cost.Circuit
import Mathlib.Tactic.Positivity

/-! Convex comparison across profiles with a common skeleton. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Finset

variable {m C k : ℕ} {S : Finset ℕ}
    {X Y : ℕ → ℝ} {Z : ℕ → ℕ → ℝ} {f g : Profile} {h : ℕ → Profile} {K : Mask} {w : Word}

lemma Circuit.unique (p : Circuit m w f K X) (q : Circuit m w g K Y)
    (e : ∀ j ∈ labels m, K j = true → f j = g j) :
    ∀ i ≤ m, X i = Y i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [p.1,q.1]
    | succ i =>
      obtain ⟨l,r,a⟩ := p.2 i hi
      have aux (n : ℕ) (hn : n < 3) (x : ℝ) :
          wire K f (i,n) x = wire K g (i,n) x := by
        unfold wire
        split
        · rename_i h
          rw [e (i,n) (mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hn⟩) h]
        rfl
      rw [ih _ (by omega : w.left i < i+1) (by omega),ih _ (by omega : w.right i < i+1) (by omega),
        aux 0 (by decide),aux 1 (by decide),aux 2 (by decide)] at a
      exact a.unique (q.2 i hi).2.2

def Split (S : Finset ℕ) (k : ℕ) (K : Mask) (f g : Profile) (h : ℕ → Profile) (j : Label) :=
  if K j then f j = g j ∧ ∀ i ∈ S, h i j = g j else ∃ i ∈ S, h i j+k ≤ f j

lemma mix_wire {j : Label} {x y : ℝ} {u : ℕ → ℝ}
    (cond : Split S (k+C) K f g h j) (b : 2*S.card ≤ 2^k)
    (mix : Blend S x y u) (top : x ≤ 1) (low : ∀ i ∈ S, 0 ≤ u i)
    (cases' : x = 0 ∨ ∀ i ∈ S, 1 / 2^C ≤ u i) :
    Blend S (wire full f j x) (wire K g j y) (fun i => wire full (h i) j (u i)) := by
  unfold Split at cond
  simp only [wire,full,ite_true]
  split at cond
  · rename_i e
    rw [ite_eq_left e,cond.1]
    exact blend_congr (mix.div _) (fun i hi => by rw [cond.2 i hi])
  rename_i e
  rw [ite_eq_right e]
  rcases cases' with rfl|a
  · unfold Blend
    simp only [zero_div,mul_zero,zero_add]
    exact sum_nonneg (fun i hi => div_nonneg (low i hi) (by positivity))
  obtain ⟨i,hi,t⟩ := cond
  exact blend_vanish top low b ⟨i,hi,by omega,a i hi⟩

lemma Circuit.compare (p : Circuit m w f full X) (q : Circuit m w g K Y)
    (r : ∀ i ∈ S, Circuit m w (h i) full (Z i))
    (cond : ∀ j ∈ labels m, Split S (k+C) K f g h j)
    (b : 2*S.card ≤ 2^k)
    (top : ∀ j ≤ m, X j ≤ 1)
    (low : ∀ i ∈ S, ∀ j ≤ m, 0 ≤ Z i j ∧ (0 < j → 1 / 2^C ≤ Z i j)) :
    Blend S (X m) (Y m) (fun i => Z i m) := by
  have cmp (t : ℕ) (ht : t ≤ m) : Blend S (X t) (Y t) (fun i => Z i t) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      cases t with
      | zero =>
        rw [p.1,q.1]
        exact blend_congr (blend_constant _) (fun i hi => (r i hi).1.symm)
      | succ t =>
        obtain ⟨l,u,d⟩ := p.2 t ht
        have s (n : ℕ) (hn : n < 3) := cond (t,n) (mem_product.mpr ⟨mem_range.mpr ht,mem_range.mpr hn⟩)
        have aux (n : ℕ) (hn : n < 3) (j : ℕ) (hj : j ≤ t) :=
          mix_wire (s n hn) b (ih j (by omega) (by omega)) (top j (by omega))
            (fun i hi => (low i hi j (by omega)).1) (by
              cases j with
              | zero => exact .inl p.1
              | succ j => exact .inr (fun i hi => (low i hi _ (by omega)).2 (by omega)))
        have time := mix_wire (s 2 (by decide)) b (blend_constant 1) le_rfl (fun _ _ => zero_le_one)
          (.inr (fun _ _ => one_div_le_one_div_of_le zero_lt_one
            (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans_eq (one_div_one)))
        exact (aux 0 (by decide) _ l).gate (aux 1 (by decide) _ u) time d
          (q.2 t ht).2.2 (fun i hi => ((r i hi).2 t ht).2.2)
  exact cmp _ le_rfl

end AMC.Cost
