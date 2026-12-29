module

public import Proofs.ChainMap

@[expose] public section

namespace ProductVolume.Fock

open Finset Equiv Singular
noncomputable section

abbrev Form (V : Type*) (n : ℕ) := (Fin n → V) → ℝ
variable {V : Type*} {n : ℕ}

def alternating (F : Form V n) : Prop :=
  ∀ (x : Fin n → V) (σ : Perm (Fin n)), F (x ∘ σ) = sgn σ * F x

def put (i : V) (x : Fin n → V) : Fin (n+1) → V := Fin.cons i x
@[simp] theorem put_zero (i : V) (x : Fin n → V) : put i x 0 = i := rfl
@[simp] theorem put_succ (i : V) (x : Fin n → V) (j : Fin n) : put i x j.succ = x j :=
  Fin.cons_succ _ _ _

def I (i : V) : Form V (n+1) →ₗ[ℝ] Form V n where
  toFun F x := F (put i x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def E (v : V → ℝ) : Form V n →ₗ[ℝ] Form V (n+1) where
  toFun F x := ∑ t, (-1:ℝ)^t.val * v (x t) * F (x ∘ t.succAbove)
  map_add' _ _ := by ext;simp [mul_add,sum_add_distrib]
  map_smul' a f := by
    ext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem E_apply (v : V → ℝ) (F : Form V n) (x : Fin (n+1) → V) :
    E v F x = ∑ t, (-1:ℝ)^t.val * v (x t) * F (x ∘ t.succAbove) := rfl
@[simp] theorem I_apply (i : V) (F : Form V (n+1)) (x : Fin n → V) :
    I i F x = F (put i x) := rfl

theorem car (i : V) (v : V → ℝ) (F : Form V (n+1)) :
    I i (E v F) = v i • F - E v (I i F) := by
  ext x
  rw [I_apply,E_apply,Fin.sum_univ_succ,put_zero,Fin.succAbove_zero,
    show put i x ∘ Fin.succ = x by ext; simp,Fin.val_zero,pow_zero,one_mul,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,E_apply,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have h : put i x ∘ j.succ.succAbove = put i (x ∘ j.succAbove) := by
    funext a
    cases a using Fin.cases <;> simp [Fin.succ_succAbove_succ]
  rw [h,put_succ,I_apply,Fin.val_succ,pow_succ]
  ring

theorem vacuum (i : V) (v : V → ℝ) (F : Form V 0) : I i (E v F) = v i • F := by
  ext x
  rw [I_apply,E_apply,Fin.sum_univ_one,put_zero,Fin.val_zero,pow_zero,one_mul,
    Subsingleton.elim (put i x ∘ Fin.succAbove 0) x]
  rfl

theorem alternating.sum {α : Type*} {g : α → Form V n} {s : Finset α}
    (h : ∀ i ∈ s, alternating (g i)) : alternating (∑ i ∈ s, g i) := by
  intro x σ
  simp only [Finset.sum_apply,mul_sum]
  exact sum_congr rfl fun i hi => h i hi x σ

theorem alternating.smul {F : Form V n} (h : alternating F) (a : ℝ) :
    alternating (a • F) := by
  intro x σ
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h x σ,mul_left_comm]

theorem alternating.contract {F : Form V (n+1)} (h : alternating F) (i : V) :
    alternating (I i F) := by
  intro x σ
  cases n with
  | zero =>
    rw [Subsingleton.elim σ 1];simp [sgn]
  | succ k =>
    have e : put i x ∘ Perm.decomposeFin'Symm 0 σ = put i (x ∘ σ) := by
      funext a;cases a using Fin.cases <;> simp
    rw [I_apply,I_apply,← e,h]
    simp [sgn,Perm.sign_decomposeFin'Symm]

end
end ProductVolume.Fock
