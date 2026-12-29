module

public import Proofs.Supports

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Finset
open scoped Classical
noncomputable section

variable {B : Type} [Group B] {n : ℕ}
    {f : C B (n+3)} {D : ℝ} {t : Fin (n+3) → Q B}

def cost (f : C B (n+3)) (t : Fin (n+3) → Q B) (a : Fin (n+3)) :=
  ∑ i, sign a * beta i f (face t a)

theorem cost_bound (hn : 1 ≤ n) (ha : alternating f) (hd : 0 ≤ D) (hb : ∀ t, |f t| ≤ D)
    (a : Fin (n+3)) : |cost f t a| ≤ D := by
  by_cases he : ∃ i, beta i f (face t a) ≠ 0
  · obtain ⟨i,hi⟩ := he
    unfold cost
    rw [sum_eq_single i]
    · rw [abs_mul,abs_sign,one_mul]
      exact beta_bound hn ha hd hb _ _
    · intro j _ hj
      have hh : beta j f (face t a) = 0 := by
        by_contra he
        exact hj (unique_type hn ha he hi)
      rw [hh,mul_zero]
    · simp
  · push Not at he
    simpa [cost,he] using hd

omit [Group B] in
theorem raw_bound (hb : ∀ t, |f t| ≤ D) (i : I) : |raw i f t| ≤ 2*D := by
  exact (abs_sub _ _).trans (by linarith [hb (pr i false ∘ t),hb (pr i true ∘ t)])

theorem correction_bound (hn : 1 ≤ n) (ha : alternating f)
    (hd : 0 ≤ D) (hb : ∀ t, |f t| ≤ D) (ht : ∀ i c, ¬ inside i (face t c))
    {i : I} {a : Fin (n+3)} (h : beta i f (face t a) ≠ 0) :
    |∑ j, d (beta j f) t| ≤ 4*D := by
  have he : (∑ j, d (beta j f) t) = ∑ b, cost f t b := by
    unfold d cost
    rw [sum_comm]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  by_cases hg : 2 ≤ n
  · obtain ⟨r,hr⟩ := active_bound hg ht h (fun _ _ h' => big_same hg ha h h')
    let S : Finset (Fin (n+3)) := {a,r}
    rw [← sum_subset (subset_univ S)]
    · have hcard : S.card ≤ 2 := (card_insert_le _ _).trans (by simp)
      calc
        _ ≤ ∑ _ ∈ S, D := sum_le_sum (fun _ _ => cost_bound hn ha hd hb _)
        _ = (S.card:ℝ)*D := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.trans (by decide : 2 ≤ 4)) hd
    · intro b _ bh
      simp only [S,mem_insert,mem_singleton,not_or] at bh
      simp [cost,hr b bh.1 bh.2]
  · have hn' : n=1 := by omega
    calc
      _ ≤ ∑ _ : Fin (n+3), D := sum_le_sum (fun _ _ => cost_bound hn ha hd hb _)
      _ = 4*D := by simp [hn']

theorem norm_correction (hn : 1 ≤ n) (ha : alternating f) (hi : invariant f)
    (hc : d f = 0) (hd : 0 ≤ D) (hb : ∀ t, |f t| ≤ D) (t : Fin (n+3) → Q B) :
    |corrected f t| ≤ D := by
  by_cases hp : ∃ i c, inside i (face t c)
  · obtain ⟨i,c,hc'⟩ := hp
    rw [peripheral hn ha hi hc _ hc',abs_zero]
    exact hd
  push Not at hp
  unfold corrected
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 6)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).mpr
  by_cases he : ∃ i a, beta i f (face t a) ≠ 0
  · obtain ⟨i,a,h⟩ := he
    obtain ⟨x,y,hxy,hh⟩ := same_pair hn h
    rw [sum_eq_single i]
    · have h₁ := raw_bound (t := t) hb i
      have h₂ := correction_bound hn ha hd hb hp h
      exact (abs_sub _ _).trans (by linarith)
    · exact fun _ _ hj => blocks_raw ha hh hxy hj
    · simp
  · push Not at he
    simp only [d,he,mul_zero,sum_const_zero,sub_zero]
    calc
      _ ≤ ∑ j, |raw j f t| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : I, 2*D := sum_le_sum (fun j _ => raw_bound hb j)
      _ = _ := by simp [I];ring

end
end ZeroSeminorm.Diagonal
