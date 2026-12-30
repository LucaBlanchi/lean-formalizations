module

public import Proofs.LateShift

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter

lemma congruent (M : ℕ → ℕ → ℕ) (hM : ∀ i j, 0 < M i j)
    (R : ℕ → ℕ → Prop) (hR : ∀ i, ∀ᶠ n in atTop, R i n) :
    ∃ k : ℕ → ℕ, (∀ i, R i (k i)) ∧ ∀ i j, i ≤ j → ∃ t, k j = k i + M i (k i) * t := by
  let C := ℕ × ℕ
  have hh (i : ℕ) (c : C) : ∃ t : ℕ, 0 < c.2 → R i (c.1 + c.2*t) := by
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hR i)
    refine ⟨m,fun h => hm _ ?_⟩
    exact (Nat.le_mul_of_pos_left m h).trans (Nat.le_add_left _ _)
  choose t ht using hh
  let next (i : ℕ) (c : C) := c.1 + c.2 * t i c
  let a := Nat.rec (motive:=fun _ => C) (0,1) (fun i c => (next i c,c.2 * M i (next i c)))
  let k (i : ℕ) := (a (i+1)).1
  have hm (i : ℕ) : (a (i+1)).2 = (a i).2 * M i (k i) := rfl
  have hp (i : ℕ) : 0 < (a i).2 := by
    induction i with
    | zero => exact Nat.zero_lt_one
    | succ i ih => rw [hm]; exact Nat.mul_pos ih (hM _ _)
  have he (i j : ℕ) (h : i ≤ j) :
      M i (k i) ∣ (a (j+1)).2 ∧ ∃ s, k j = k i + M i (k i)*s := by
    induction h with
    | refl => exact ⟨by rw [hm]; exact dvd_mul_left _ _,0,by simp⟩
    | @step j h ih =>
      refine ⟨by rw [hm (j+1)]; exact dvd_mul_of_dvd_left ih.1 _,?_⟩
      obtain ⟨⟨d,hd⟩,s,hs⟩ := ih
      refine ⟨s+d*t (j+1) (a (j+1)),?_⟩
      change k j + (a (j+1)).2*t (j+1) (a (j+1)) = _
      rw [hd,hs,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  exact ⟨k,fun i => ht i (a i) (hp i),fun i j h => (he i j h).2⟩

end ProfiniteFibres.Tower
