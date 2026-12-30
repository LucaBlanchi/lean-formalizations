module

public import Proofs.Frequency

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street

lemma moment_bound {ι H : Type} [Group H] [Fintype ι] [Nonempty ι] (b : ι → H)
    {α : Type} [Fintype α] [Nonempty α] {r B : ℝ} (hr : 1 ≤ r)
    (small : ∀ n, 1 + lazy α ι * (r-1) * B * green (plan α ι) (jump b) n 1 ≤ B)
    (p : lazy α ι * (r-1) * B ≤ B)
    {n : ℕ} (hn : 0 < n) :
    ((plan α ι).runs n).avg (fun s => moment b 1 s r) ≤ (B+2)*n := by
  let F (k : ℕ) := (r:ℝ)^k-1
  have f0 : F 0 = 0 := by simp [F]
  have bd (j : ℕ) : lazy α ι * dwell b α j 1 (fun k => F (k+1)-F k) ≤ B := by
    refine le_trans ?_ p
    have e (k) : F (k+1)-F k = (r-1)*(r:ℝ)^k := by unfold F; rw [pow_succ]; ring
    have h := (dwell_exp b α hr small j 1).trans (small j)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ lazy_pos.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr))
    simp only [dwell,e,Trial.avg_mul,le_refl]
  have h := total_upper b α f0 B bd n 1
  have le (s : List (Option ι)) (hs : s.length = n) :
      moment b 1 s r ≤ total b 1 s F + 2*n := by
    have card : ((foot b 1 s).card : ℝ) ≤ 2*n := by
      exact_mod_cast ((foot_card b 1 s).trans (by omega : s.length+1 ≤ 2*n))
    simp only [total,moment,F,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    linarith
  refine (((plan α ι).runs_length n).mono le).trans ?_
  rw [Trial.avg_add,Trial.avg_const]
  linarith

namespace Fixed
abbrev D := Dir 3072
abbrev X := Grid 3072
abbrev base := grid 3072
abbrev alphabet := Step Letter D
def velocity (R : Policy) := rate (act base (letter R))

lemma card_D : Fintype.card D = 196608 := dirs 3072
lemma card_letter : Fintype.card Letter = 33 := by simp [Letter,Color,ZMod.card]
lemma card_steps : Fintype.card alphabet = 786465 := by rw [degree,card_D,card_letter]
lemma pace : lazy Letter D = 33/786465 := by rw [lazy,card_letter,card_steps]; norm_num
lemma few (n : ℕ) : green (plan Letter D) (jump base) n 1 ≤ 1001/1000 := by
  have e := (green_lazy Letter base n 1).trans (grid_sum 3072 n)
  rw [pace] at e
  norm_num at e
  linarith

lemma sparse (n : ℕ) : lazy Letter D * green (plan Letter D) (jump base) n 1 ≤ 1/4 := by
  rw [pace]; linarith [few n]

lemma moment_le {n : ℕ} (hn : 0 < n) :
    ((plan Letter D).runs n).avg (fun s => moment base 1 s 22000) ≤ 22*n := by
  rw [show (22:ℝ) = 20+2 by norm_num]
  refine moment_bound (B := 20) base (by norm_num) ?_ ?_ hn
  · intro j; rw [pace]; linarith [few j]
  rw [pace]; norm_num

end Fixed
end Cheeger.Speed.Route
