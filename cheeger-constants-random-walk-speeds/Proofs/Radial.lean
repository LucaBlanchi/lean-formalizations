module
public import Proofs.Mark
@[expose] public section
noncomputable section
namespace Cheeger.Speed
open Finset Classical Filter

theorem radial (g : F) (f : ℝ → ℝ) (hf : f 1 ≤ f (-1)) :
    ∑ a ∈ moves, f (len (a*g)) ≤
      3 * f ((len g : ℝ)+1) + f ((len g : ℝ)-1) := by
  rw [moves,sum_image inj.injOn]
  simp only [len,front]
  cases e : g.toWord with
  | nil =>
    simp [Fintype.card_prod]
    linarith
  | cons a w =>
    let b := (a.1,!a.2)
    have he (z : Label) : some a = some (z.1,!z.2) ↔ z = b := by
      rcases a with ⟨i,j⟩
      rcases z with ⟨p,q⟩
      simp [b,eq_comm,Bool.eq_not_iff]
    simp only [List.head?_cons,he]
    rw [← add_sum_erase _ _ (mem_univ b)]
    simp only [ite_true,List.tail_cons,List.length_cons,Nat.cast_succ,add_sub_cancel_right]
    have eq (z : Label) (m : z ∈ univ.erase b) : z ≠ b := (mem_erase.mp m).1
    have hh : (univ.erase b).card = 3 := by rw [card_erase_of_mem (mem_univ _),card_univ]; decide
    rw [sum_congr (s₂ := univ.erase b) (g := fun _ => f ((w.length:ℝ)+1+1)) rfl (by intro z m; simp [eq z m])]
    rw [sum_const,hh,nsmul_eq_mul,add_comm]; simp

def sq (v : ℝ) (n : ℕ) (g : F) := ((len g : ℝ) - v*n)^2

theorem fast (n : ℕ) (g : F) :
    (∑ a ∈ moves, sq (1/2) (n+1) (a*g)) ≤ 4*(sq (1/2) n g + 1) := by
  have hh := radial g (fun x => (x - 1/2 * ((n+1 : ℕ) : ℝ))^2)
    (by push_cast; nlinarith [(Nat.cast_nonneg (α := ℝ) n)])
  unfold sq
  push_cast at hh ⊢
  linarith

theorem slow (n : ℕ) (g : F) :
    (∑ a ∈ lazyMoves, sq (2/5) (n+1) (a*g)) ≤ 5*(sq (2/5) n g + 1) := by
  have hh := radial g (fun x => (x - 2/5 * ((n+1 : ℕ) : ℝ))^2)
    (by push_cast; nlinarith [(Nat.cast_nonneg (α := ℝ) n)])
  rw [lazyMoves,sum_insert absent,one_mul]
  unfold sq
  push_cast at hh ⊢
  linarith
end Cheeger.Speed
