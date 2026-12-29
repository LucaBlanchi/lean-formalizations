module

public import Proofs.FockPairs

@[expose] public section

namespace ProductVolume.Fock

open Finset Equiv
noncomputable section
variable {V : Type*} {n : ℕ}

theorem insert (G : Form V (n+1)) (h : alternating G)
    (b : E 1 G = 0) (y : Fin (n+3) → V) :
    G (y ∘ slot) = ∑ i : Fin (n+1), G ((y ∘ swap (slot i) 0) ∘ slot) := by
  let u : Fin (n+1) ↪ Fin (n+3) := ⟨slot,fun i j e => by simpa [slot] using e⟩
  let w : Fin (n+2) → Fin (n+3) := Fin.cons 0 u
  have H := congrFun b (y ∘ w)
  rw [E_apply,Fin.sum_univ_succ,Fin.val_zero,pow_zero,Pi.one_apply,
    one_mul,one_mul,Pi.zero_apply] at H
  have Z : (y ∘ w) ∘ Fin.succAbove 0 = y ∘ slot := by
    funext j;simp [w,u];rfl
  have B (i : Fin (n+1)) :
      (-1:ℝ)^i.succ.val * (1 : V → ℝ) ((y ∘ w) i.succ) * G ((y ∘ w) ∘ i.succ.succAbove) =
        -G ((y ∘ swap (slot i) 0) ∘ slot) := by
    have e : (y ∘ swap (slot i) 0) ∘ slot = ((y ∘ w) ∘ i.succ.succAbove) ∘ i.cycleRange := by
      change y ∘ (swap (u i) 0 ∘ u) = _
      rw [← Singular.insert_slot u i 0 (by simp;intro k;exact Fin.succ_ne_zero k.succ)];rfl
    rw [e,h _ i.cycleRange]
    simp [Singular.sgn,Fin.sign_cycleRange,pow_succ]
  rw [Z,sum_congr rfl fun i _ => B i,sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero] at H
  exact H

theorem raw_tail (A : Two V) (a : skew A) {G : Form V (n+1)}
    (h : alternating G) (b : E 1 G = 0) (x : Fin (n+3) → V) :
    total (raw A G) x = ((n:ℝ)+1) * total (tailTerm A G 0) x := by
  let U (i : Fin (n+1)) : Form V (n+3) := fun y =>
    A (y 0) (y 1) * G ((y ∘ swap (slot i) 0) ∘ slot)
  have he : raw A G = ∑ i, U i := by
    ext y
    rw [raw,insert G h b y,mul_sum,Finset.sum_apply]
  have H (i : Fin (n+1)) : total (U i) x = total (tailTerm A G 0) x := by
    have Z : slot i ≠ 0 := Fin.succ_ne_zero _
    have H₁ : (1:Fin (n+3)) ≠ slot i :=
      fun B => Fin.succ_ne_zero _ (Fin.succ_injective _ B.symm)
    have X := flip (tailTerm A G i) x _ _ Z
    have Y (y : Fin (n+3) → V) : tailTerm A G i (y ∘ swap (slot i) 0) = -U i y := by
      simp only [tailTerm,Function.comp_apply,swap_apply_of_ne_of_ne H₁ one_ne_zero,
        swap_apply_left,U]
      rw [a (y 1) (y 0),neg_mul]
    rw [funext Y,same_tail A h x i 0] at X
    simpa only [total,mul_neg,sum_neg_distrib,neg_inj] using X
  rw [he,total_sum];simp_rw [H];simp

def path (F : Form V 3) (G : Form V (n+1)) : Form V (n+3) :=
  fun x => F ![x 0,x 1,x (slot 0)] * G (x ∘ slot)

def edge (A : Two V) (x : Fin 2 → V) := A (x 0) (x 1)
theorem three (A : Two V) (x : Fin 3 → V) :
    E 1 (edge A) x = A (x 1) (x 2) - A (x 0) (x 2) + A (x 0) (x 1) := by
  rw [E_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (-1:ℝ)^0 * 1 * A (x 1) (x 2) +
    ((-1:ℝ)^1 * 1 * A (x 0) (x 2) + (-1:ℝ)^2 * 1 * A (x 0) (x 1)) = _
  ring

theorem path_total (A : Two V) {G : Form V (n+1)} (x : Fin (n+3) → V) :
    total (path (E 1 (edge A)) G) x = total (raw A G) x + 2 * total (tailTerm A G 0) x := by
  let U : Form V (n+3) := fun y => tailTerm A G 0 (y ∘ swap 0 1)
  have E' (y : Fin (n+3) → V) :
      path (E 1 (edge A)) G y = raw A G y + tailTerm A G 0 y - U y := by
    have Z : (swap (0:Fin (n+3)) 1) ∘ slot = slot := by
      funext i
      erw [Function.comp_apply,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ e))]
    rw [path,three,raw,tailTerm]
    have W : U y = A (y 0) (y (slot 0)) * G (y ∘ slot) := by
      simp only [U,tailTerm,Function.comp_apply,swap_apply_right,
        show swap (0:Fin (n+3)) 1 (slot 0) = slot 0 from congrFun Z _,Function.comp_assoc,Z]
    rw [W]
    change (A (y 1) (y (slot 0)) - A (y 0) (y (slot 0)) + A (y 0) (y 1))*_ = _
    ring
  have W : total U x = -total (tailTerm A G 0) x := flip _ _ _ _ zero_ne_one
  have H : total (path (E 1 (edge A)) G) x =
      total (raw A G) x + total (tailTerm A G 0) x - total U x := by
    simp only [total,E',mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  linarith

end
end ProductVolume.Fock
