module

public import Proofs.TreePrice

@[expose] public noncomputable section

namespace Cheeger.Speed.Mini
open Classical Finset Street Route

abbrev Y := FreeGroup (Fin 28)
abbrev Dir := Fin 28 × Bool
def base (i : Dir) : Y := FreeGroup.mk [i]

lemma frame : Frame base := by
  constructor
  · intro i j e
    simpa [base] using congrArg FreeGroup.toWord e
  · rintro ⟨i,b⟩; exact ⟨(i,!b),by cases b <;> rfl⟩
  intro i e
  have := congrArg FreeGroup.toWord e
  simp [base] at this

lemma dir_card : Fintype.card Dir = 56 := by decide
lemma deg : Fintype.card (Step Letter Dir) = 237 := by rw [degree,letter_card,dir_card]

def potential (p : Y) := (55/54:ℝ)*(1/55)^p.toWord.length

lemma potential_pos (p : Y) : 0 < potential p := by unfold potential; positivity

lemma superharmonic (p : Y) :
    (if p = 1 then 1 else 0) +
      (Trial.uniform Dir).avg (fun i => potential (p*base i)) ≤ potential p := by
  rw [Trial.avg_uniform,dir_card,Nat.cast_ofNat]
  by_cases e : p = 1
  · subst p
    have eq (i : Dir) : potential (1*base i) = 1/54 := by norm_num [potential,base]
    simp only [eq,sum_const,nsmul_eq_mul,card_univ,dir_card]
    norm_num [potential]
  rw [ite_eq_right e,zero_add,div_le_iff₀ (by norm_num)]
  let i : Dir := ((p.toWord.getLast?.getD (0,false)).1,!(p.toWord.getLast?.getD (0,false)).2)
  have l (j : Dir) (h : j ≠ i) : potential (p*base j) = potential p/55 := by
    rcases j with ⟨a,b⟩
    have ne : p.toWord.getLast? ≠ some (a,!b) := by
      intro q
      apply h
      simp [i,q]
    simp only [potential,base,FreeGroup.toWord_mul_mk_eq,ite_eq_right ne,
      List.concat_eq_append,List.length_append,List.length_singleton,pow_succ]
    ring
  have u : potential (p*base i) ≤ 55*potential p := by
    have t : p.toWord.length ≤ (p*base i).toWord.length+1 := by
      unfold base
      rcases i with ⟨a,b⟩
      rw [FreeGroup.toWord_mul_mk_eq]
      split <;> simp <;> omega
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/55) (by norm_num) t
    rw [pow_succ] at h
    unfold potential; linarith
  rw [← add_sum_erase _ _ (mem_univ i),sum_congr (s₂ := univ.erase i)
    (g := fun _ => potential p/55) rfl (fun j hj => l j (mem_erase.mp hj).1),
    sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,dir_card]
  norm_num; linarith

lemma visits (n : ℕ) (p : Y) : green (Trial.uniform _) base n p ≤ potential p := by
  induction n generalizing p with
  | zero => rw [green_zero]; exact (potential_pos p).le
  | succ n ih =>
    rw [green_succ]
    refine (add_le_add ?_ (Trial.mono _ fun _ => ih _)).trans (superharmonic p)
    split <;> simp_all

lemma pace : lazy Letter Dir = 13/237 := by rw [lazy,letter_card,deg]; norm_num
lemma few (n : ℕ) : green (plan Letter Dir) (jump base) n 1 ≤ 10777/10000 := by
  have e := (green_lazy Letter base n 1).trans (visits n 1)
  rw [pace] at e
  norm_num [potential] at e
  linarith

lemma sparse (n : ℕ) :
    lazy Letter Dir * green (plan Letter Dir) (jump base) n 1 ≤ 1/4 := by
  rw [pace]; linarith [few n]

lemma moment_le {n : ℕ} (hn : 0 < n) :
    ((plan Letter Dir).runs n).avg (fun s => moment base 1 s beta) ≤ 202*n := by
  rw [show (202:ℝ) = 200+2 by norm_num]
  refine moment_bound (B := 200) base (by unfold beta; norm_num) ?_ ?_ hn
  · intro j; rw [pace]; unfold beta; linarith [few j]
  rw [pace]; unfold beta; norm_num

end Cheeger.Speed.Mini
