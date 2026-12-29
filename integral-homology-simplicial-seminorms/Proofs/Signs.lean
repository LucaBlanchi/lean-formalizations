module

public import Proofs.NormCorrection
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Equiv.Perm Finset
open scoped Classical
noncomputable section

abbrev P (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ} {X : Type}

def parity (σ : P n) : ℝ := ((σ.sign : ℤ) : ℝ)

def alt (f : C X n) := ∀ t (σ : P n), f (t ∘ σ) = parity σ * f t

theorem parity_mul (σ τ : P n) : parity (σ*τ) = parity σ * parity τ := by simp [parity]

theorem parity_move (i : Fin (n+2)) (σ : P (n+1)) :
    parity (decomposeFin'Symm i σ) = sign i * parity σ := by
  simp [parity,sign,sign_decomposeFin'Symm]

theorem sign_sq (i : Fin n) : sign i * sign i = 1 := by
  unfold sign
  rw [← mul_pow,neg_one_mul,neg_neg,one_pow]

theorem alt.no_repeat {f : C X n} (ha : alt f) (t) (h : f t ≠ 0) : Function.Injective t := by
  intro i j he
  by_contra hn
  have hh := ha t (Equiv.swap i j)
  have heq : t ∘ Equiv.swap i j = t := by
    funext a
    by_cases h : a = i
    · simp [h,he]
    by_cases h' : a = j
    · simp [h',he]
    simp [Equiv.swap_apply_of_ne_of_ne h h']
  have hs : parity (Equiv.swap i j) = -1 := by simp [parity,sign_swap hn]
  rw [heq,hs] at hh
  exact h (by linarith)

theorem alt.core {f : C X (n+2)} (ha : alt f) : alternating f := by
  refine ⟨ha.no_repeat,?_⟩
  intro t i
  have he : prepend (t i) (face t i) = t ∘ decomposeFin'Symm i 1 := by
    funext j
    refine Fin.cases rfl (fun k => ?_) j
    simp [face]
  have h₁ : parity (1:P (n+1)) = 1 := by simp [parity]
  rw [he,ha,parity_move,h₁,mul_one,← mul_assoc,sign_sq,one_mul]

theorem alt.fixed {f : C X (n+2)} (ha : alt f) (x : X) :
    alt (fun v => f (prepend x v)) := by
  intro v σ
  have he : prepend x (v ∘ σ) = prepend x v ∘ decomposeFin'Symm 0 σ := by
    funext j
    refine Fin.cases rfl (fun k => ?_) j
    simp
  dsimp only
  rw [he,ha,parity_move]
  simp [sign]

theorem delete_perm (σ : P (n+2)) (i : Fin (n+2)) :
    ∃ τ : P (n+1), σ ∘ i.succAbove = (σ i).succAbove ∘ τ ∧
      sign i * parity τ = parity σ * sign (σ i) := by
  obtain ⟨⟨j,τ⟩,he⟩ := decomposeFin'.symm.surjective (σ * decomposeFin'Symm i 1)
  rw [decomposeFin'_symm] at he
  have hj : j = σ i := DFunLike.congr_fun he 0
  subst j
  refine ⟨τ,funext (fun k => (DFunLike.congr_fun he k.succ).symm),?_⟩
  have hh := congrArg parity he
  have h₁ : parity (1:P (n+1)) = 1 := by simp [parity]
  rw [parity_mul,parity_move,parity_move,h₁,mul_one] at hh
  calc
    _ = sign i * (sign (σ i) * sign (σ i)) * parity τ := by rw [sign_sq,mul_one]
    _ = sign i * sign (σ i) * (sign (σ i) * parity τ) := by ring
    _ = parity σ * sign (σ i) * (sign i * sign i) := by rw [hh];ring
    _ = _ := by rw [sign_sq,mul_one]

theorem alt_sum (F : X → C X (n+1)) (h : ∀ x, alt (F x)) :
    alt (fun t => ∑ i, sign i * F (t i) (face t i)) := by
  intro t σ
  dsimp only
  rw [← Equiv.sum_comp σ (fun i => sign i * F (t i) (face t i)),mul_sum]
  apply sum_congr rfl
  intro i _
  obtain ⟨τ,he,hp⟩ := delete_perm σ i
  rw [show face (t ∘ σ) i = face t (σ i) ∘ τ by unfold face;rw [Function.comp_assoc,he]; rfl,
    h,← mul_assoc,hp,mul_assoc]
  rfl

theorem alt.diff {f : C X (n+1)} (ha : alt f) : alt (d f) := alt_sum (fun _ => f) (fun _ => ha)

end
end ZeroSeminorm.Diagonal
