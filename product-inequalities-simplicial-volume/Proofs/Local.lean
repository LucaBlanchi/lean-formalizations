module

public import Proofs.Triangles

@[expose] public section
open Equiv Finset
namespace ProductVolume
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {S : Finset V} {f g : Perm V → ℝ} {r : V}

theorem tournament (q : ℕ) (hS : S.card = 3) (ht : Sᶜ.card = q) (hr : r ∈ S)
    (hf : Face S f) (hg : Face (insert r Sᶜ) g) :
    2 * (q + ↑(q % 2) + 1 : ℝ) * |cup f g| ≤ (q + ↑(q % 2) + 2 : ℝ) := by
  obtain ⟨a,b,ab,h⟩ := card_eq_two.mp (show (S.erase r).card = 2 by
    rw [card_erase_of_mem hr,hS])
  obtain ⟨ar,ha⟩ := mem_erase.mp (show a ∈ S.erase r by simp [h])
  obtain ⟨br,hb⟩ := mem_erase.mp (show b ∈ S.erase r by simp [h])
  have k := row_bound hf hg hr ha hb ar br ab q ht
  rcases (show q % 2 = 0 ∨ q % 2 = 1 by omega) with odd|odd
  · rw [odd,Nat.cast_zero] at k
    simp only [odd, Nat.cast_zero]
    refine le_of_mul_le_mul_left ?_ (show 0 < (q + 2 : ℝ) by positivity)
    linarith
  · rw [odd,Nat.cast_one] at k
    simp only [odd, Nat.cast_one]
    refine le_of_mul_le_mul_left ?_ (show 0 < (q + 1 : ℝ) by positivity)
    linarith

theorem two (q : ℕ) (hq : 2 ≤ q) (hS : S.card = 3) (ht : Sᶜ.card = q) (hr : r ∈ S)
    (hf : Face S f) (hg : Face (insert r Sᶜ) g) :
    |cup f g| ≤ if q = 2 then 2 / 3 else 3 / 5 := by
  have k := tournament q hS ht hr hf hg
  split
  · rename_i e; rw [e] at k; norm_num at k; linarith
  · have h : 4 ≤ (q : ℝ) + ↑(q % 2) := by
      exact_mod_cast (show 4 ≤ q + q % 2 by omega)
    refine le_of_mul_le_mul_left ?_ (show 0 < 2 * ((q : ℝ) + ↑(q % 2) + 1) by positivity)
    linarith

theorem higher (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hs : S.card = p + 1) (ht : Sᶜ.card = q) (hr : r ∈ S)
    (hf : Face S f) (hg : Face (insert r Sᶜ) g) : |cup f g| ≤ 3 / 5 := by
  have k := euclidean p q (by omega) (by omega) hs ht hr hf hg
  have h (d : ℕ) (hd : 3 ≤ d) : 5 ≤ weight d ∧ d + 1 ≤ weight d := by
    unfold weight
    split <;> omega
  have a : (5:ℝ) ≤ weight p := by exact_mod_cast (h p hp).1
  have b : (5:ℝ) ≤ weight q := by exact_mod_cast (h q hq).1
  have c := card_add_card_compl S
  have d : (Fintype.card V : ℝ) + 1 ≤ (weight p : ℝ) + weight q := by
    exact_mod_cast (show Fintype.card V + 1 ≤ weight p + weight q by
      have := (h p hp).2
      have := (h q hq).2
      omega)
  have w : 25 * (Fintype.card V : ℝ) ≤ 9 * (weight p : ℝ) * weight q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  have wp := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5) a
  have wq := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5) b
  have z : cup f g ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (mul_pos wp wq)
    linarith
  nlinarith [sq_abs (cup f g),abs_nonneg (cup f g)]

theorem local_bound (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hs : S.card = p + 1) (ht : Sᶜ.card = q) (hr : r ∈ S)
    (hf : Face S f) (hg : Face (insert r Sᶜ) g) :
    |cup f g| ≤ if p = 2 ∧ q = 2 then 2 / 3 else 3 / 5 := by
  by_cases a : p = 2
  · simpa [a] using two q hq (by omega : S.card = 3) ht hr hf hg
  by_cases b : q = 2
  · have t : (insert r Sᶜ).card = 3 := by rw [right_card hr,ht,b]
    have z : (insert r Sᶜ)ᶜ.card = p := by
      have := card_add_card_compl S
      have := card_add_card_compl (insert r Sᶜ)
      omega
    rw [cup_comm]
    simpa [a] using two p hp t z (mem_insert_self _ _) hg (by rwa [swap_slots hr] : Face _ f)
  simpa [a] using higher p q (by omega) (by omega) hs ht hr hf hg

end
end ProductVolume
