module
public import Proofs.Pencil.Diagonal
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K : Type} [Field K] {r : ℕ}

variable (T : Stab K r)

theorem low_coord (j i : Fin r) : (T.val (f K j)).2 i = (factor T)⁻¹ * (Pi.single j (1:K) : Fin r → K) i := by
  have he := T.property.1 (e K i.castSucc) (f K j)
  rw [image_e,map_smul,LinearMap.smul_apply,A_e,A_e,smul_eq_mul] at he
  rw [← inv_mul_cancel_left₀ (factor_ne T) ((T.val (f K j)).2 i),he]; rfl

theorem upper_sym (a : Fin r ↪ Fin (r+1)) (h : iso (cross K a) (cross K a) T.val)
    (i j : Fin r) : (T.val (f K j)).1 (a i) = (T.val (f K i)).1 (a j) := by
  have he := h (f K i) (f K j)
  have hz : (cross K a).val (f K i) (f K j) = 0 := by rw [cross_f]; rfl
  rw [hz] at he
  simp only [cross,LinearMap.mk₂_apply,low_coord,Pi.single_apply,Finset.sum_sub_distrib,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,mul_one] at he
  exact (mul_right_cancel₀ (inv_ne_zero (factor_ne T)) (sub_eq_zero.mp he)).symm

def encode (K : Type) [Field K] (r : ℕ) (T : Stab K r) :
    Kˣ × (Fin r → K) × (Fin r → K) :=
  (Units.mk0 (factor T) (factor_ne T),fun j => (T.val (f K j)).1 0,
    fun j => (T.val (f K j)).1 (Fin.last r))

theorem hankel (M : Fin (r+1) → Fin r → K)
    (u : ∀ i j : Fin r, M i.castSucc j = M j.castSucc i)
    (v : ∀ i j : Fin r, M i.succ j = M j.succ i)
    (z : ∀ i, M 0 i = 0) (t : ∀ i, M (Fin.last r) i = 0)
    (i : Fin (r+1)) (j : Fin r) : M i j = 0 := by
  induction i using Fin.induction generalizing j with
  | zero => exact z j
  | succ i ih =>
    rw [v]
    generalize j.succ = a
    cases a using Fin.lastCases with
    | last => exact t _
    | cast k => rw [u]; exact ih _

theorem encode_injective : Function.Injective (encode K r) := by
  intro T U h
  have hc : factor T = factor U := congrArg (fun t => (t.1 : K)) h
  apply Subtype.ext
  apply space_ext
  · intro i; rw [image_e,image_e,hc]
  intro j
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · let M (i : Fin (r+1)) (j : Fin r) := (T.val (f K j)).1 i - (U.val (f K j)).1 i
    apply sub_eq_zero.mp
    apply hankel M _ _ _ _ i j
    · exact fun a b => congrArg₂ (· - ·)
        (upper_sym T (Fin.castSuccEmb (n := r)) T.property.1 a b)
        (upper_sym U (Fin.castSuccEmb (n := r)) U.property.1 a b)
    · exact fun a b => congrArg₂ (· - ·)
        (upper_sym T (Fin.succEmb r) T.property.2 a b)
        (upper_sym U (Fin.succEmb r) U.property.2 a b)
    · exact fun a => sub_eq_zero.mpr (congrArg (fun t => t.2.1 a) h)
    · exact fun a => sub_eq_zero.mpr (congrArg (fun t => t.2.2 a) h)
  · rw [low_coord,low_coord,hc]

theorem stab_bound [Finite K] :
    Nat.card (Stab K r) ≤ (Nat.card K - 1) * Nat.card K^(2*r) := by
  apply (Nat.card_le_card_of_injective _ encode_injective).trans
  rw [Nat.card_prod,Nat.card_prod,Nat.card_units,two_mul,pow_add,Nat.card_fun]
  simp

end WordTests.Pencil
