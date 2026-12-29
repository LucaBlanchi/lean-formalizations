module

public import Proofs.FockPrimitive
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

namespace ProductVolume.Fock

open Finset Equiv
noncomputable section
variable {V : Type*} {n : ℕ}

theorem duplicate {F : Form V n} (a : alternating F) {x : Fin n → V}
    (h : ¬Function.Injective x) : F x = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,ne⟩ := h
  have E : x ∘ swap i j = x := by
    funext k
    by_cases b : k = i
    · subst k;simp [e]
    by_cases c : k = j
    · subst k;simp [e]
    rw [Function.comp_apply,swap_apply_of_ne_of_ne b c]
  have H := a x (swap i j)
  rw [E,Singular.sgn,Perm.sign_swap ne] at H
  simp at H
  linarith

variable [Fintype V]

theorem normalized {F : Form V n} (a : alternating F) (b : ∀ x, |F x| ≤ 1) :
    dot F F ≤ ((Fintype.card V).descFactorial n : ℝ) / Singular.mass n := by
  let u (f : Fin n ↪ V) := f.toFun
  have e : Function.Injective u := fun f g h => by ext;exact congrFun h _
  have E : ∑ i, F (u i) * F (u i) = ∑ x, F x * F x := by
    refine Fintype.sum_of_injective u e _ _ ?_ (fun _ => rfl)
    exact fun x hx => by rw [duplicate a (fun h => hx ⟨⟨x,h⟩,rfl⟩),zero_mul]
  rw [dot,← E]
  apply div_le_div_of_nonneg_right _ (Singular.mass_pos _).le
  have B : ∑ i, F (u i) * F (u i) ≤ ∑ _i : Fin n ↪ V, (1:ℝ) :=
    sum_le_sum fun i _ => by nlinarith [b (u i),sq_abs (F (u i)),abs_nonneg (F (u i))]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_embedding_eq,
    Fintype.card_fin] using B

theorem floor_energy [Nonempty V] {F : Form V 3} (a : alternating F) (z : E 1 F = 0)
    (b : ∀ x, |F x| ≤ 1) {k : ℕ} (hk : Fintype.card V = 2*k+1) (pos : 0 < k) :
    energy (matrix F) ≤ (k:ℝ)*(2*k-1)/3 := by
  rw [matrix_energy a z]
  apply (div_le_div_of_nonneg_right (normalized a b) (Nat.cast_nonneg _)).trans
  rw [hk,Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
    Nat.descFactorial_zero,show 2*k+1-2 = 2*k-1 by omega,show 2*k+1-1=2*k by omega,
    show Singular.mass 3 = 6 by norm_num [Singular.mass,Fintype.card_perm,Nat.factorial]]
  rw [Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  field_simp
  exact le_of_eq (by ring)

theorem top_energy {F : Form (Fin n) n} (h : alternating F) :
    dot F F = F id ^ 2 := by
  let u (f : Perm (Fin n)) := (f : Fin n → Fin n)
  have e : Function.Injective u := fun f g h => Equiv.ext fun j => congrFun h j
  have E : ∑ _i : Perm (Fin n), F id ^ 2 = ∑ x, F x * F x := by
    refine Fintype.sum_of_injective u e _ _ ?_ ?_
    · intro x hx
      rw [duplicate h (fun H => hx ⟨Equiv.ofBijective x
        ⟨H,Finite.surjective_of_injective H⟩,rfl⟩),zero_mul]
    · intro i
      have T : F (u i) = Singular.sgn i * F id := h id i
      rw [T,← sq,mul_pow,← sq_abs (Singular.sgn i),Singular.sgn_abs,one_pow,one_mul]
  rw [dot,← E,sum_const,card_univ,nsmul_eq_mul,div_eq_iff (Singular.mass_pos n).ne',mul_comm]
  rfl

end
end ProductVolume.Fock
