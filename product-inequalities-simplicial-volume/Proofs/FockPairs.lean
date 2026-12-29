module

public import Proofs.FockYang
public import Proofs.Evaluate

@[expose] public section

namespace ProductVolume.Fock

open Finset Equiv
noncomputable section

variable {V : Type*} {n : ℕ}

abbrev slot (i : Fin (n+1)) : Fin (n+3) := i.succ.succ

def raw (A : Two V) (G : Form V (n+1)) : Form V (n+3) :=
  fun x => A (x 0) (x 1) * G (x ∘ slot)

def tailTerm (A : Two V) (G : Form V (n+1)) (i : Fin (n+1)) : Form V (n+3) :=
  fun x => A (x 1) (x (slot i)) * G (x ∘ slot)

theorem total_sum {ι : Type*} (s : Finset ι) (G : ι → Form V n) (x : Fin n → V) :
    total (∑ i ∈ s, G i) x = ∑ i ∈ s, total (G i) x := by
  simp only [total,Finset.sum_apply,mul_sum]
  rw [sum_comm]

theorem total_raw [Fintype V] [DecidableEq V] (A : Two V) {G : Form V (n+1)}
    (h : alternating G) (x : Fin (n+3) → V) :
    total (raw A G) x = 2 * Singular.mass (n+1) * L A G x := by
  let R (i : V) (u : Fin (n+3) → V) :=
    unit i (u 0) * (A i (u 1) * G (u ∘ slot))
  have H : raw A G = ∑ i, R i := by
    ext y
    simp [raw,R,Finset.sum_apply,unit]
  have e (i : V) : total (R i) x =
      Singular.mass (n+1) * E (unit i) (E (A i) G) x := by
    let B : Form V (n+2) := fun y => A i (y 0) * G (y ∘ Fin.succ)
    have Q : total B = E (A i) (total G) := funext fun _ => total_head _ _ _
    have S : total (R i) x = E (unit i) (total B) x := total_head B x _
    rw [S,Q,total_eq h,map_smul,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [H,total_sum,L_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  simp_rw [e];rw [← mul_sum];ring

theorem flip (F : Form V n) (x : Fin n → V) (a b : Fin n) (ne : a ≠ b) :
    total (fun y => F (y ∘ swap a b)) x = -total F x := by
  rw [total,total,← sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulRight (swap a b)) _ _ ?_
  intro σ
  change _ = -(Singular.sgn (σ * swap a b) * F ((x ∘ σ) ∘ swap a b))
  rw [Singular.sgn_mul,show Singular.sgn (swap a b) = -1 by simp [Singular.sgn,Perm.sign_swap ne]]
  ring

theorem perm_slot (i j : Fin (n+1)) :
    swap (slot i) (slot j) ∘ slot = slot ∘ swap i j := by
  funext k
  by_cases a : k = i
  · subst k;simp
  by_cases b : k = j
  · subst k;simp
  simp [slot,swap_apply_of_ne_of_ne,a,b]

theorem same_tail (A : Two V) {G : Form V (n+1)} (h : alternating G) (x : Fin (n+3) → V)
    (i j : Fin (n+1)) : total (tailTerm A G i) x = total (tailTerm A G j) x := by
  by_cases e : i = j
  · rw [e]
  have z : slot i ≠ slot j := by simp [slot,e]
  have H := flip (tailTerm A G i) x _ _ z
  have B (y : Fin (n+3) → V) :
      tailTerm A G i (y ∘ swap (slot i) (slot j)) = -tailTerm A G j y := by
    have H₁ (t : Fin (n+1)) : (1:Fin (n+3)) ≠ slot t :=
      fun U => Fin.succ_ne_zero _ (Fin.succ_injective _ U.symm)
    have T : (y ∘ swap (slot i) (slot j)) ∘ slot = (y ∘ slot) ∘ swap i j :=
      congrArg (y ∘ ·) (perm_slot i j)
    rw [tailTerm,T,h _ (swap i j),show Singular.sgn (swap i j) = -1 by
      simp [Singular.sgn,Perm.sign_swap e]]
    simp [tailTerm,swap_apply_of_ne_of_ne (H₁ i) (H₁ j)]
  rw [funext B] at H
  simpa only [total,mul_neg,sum_neg_distrib,neg_inj] using H.symm

end
end ProductVolume.Fock
