module

public import Proofs.Ping
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace PadicBetti.Power

open Matrix
abbrev Two (R : Type) [CommRing R] := SpecialLinearGroup (Fin 2) R

variable {R S : Type} [CommRing R] [CommRing S]

def unitri (b : Bool) (x : R) : Two R :=
  if b then ⟨!![1,x;0,1],by simp [det_fin_two]⟩
       else ⟨!![1,0;x,1],by simp [det_fin_two]⟩

@[simp] lemma u_zero (b : Bool) : unitri b (0:R) = 1 := by
  apply SpecialLinearGroup.ext
  intro i j
  cases b <;> fin_cases i <;> fin_cases j <;> simp [unitri,one_apply]

lemma u_add (b : Bool) (x y : R) : unitri b (x+y) = unitri b x * unitri b y := by
  apply SpecialLinearGroup.ext
  intro i j
  rw [SpecialLinearGroup.coe_mul]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [unitri,mul_apply,Fin.sum_univ_two,add_comm]

lemma u_neg (b : Bool) (x : R) : unitri b (-x) = (unitri b x)⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [← u_add,neg_add_cancel,u_zero])

lemma u_pow (b : Bool) (x : R) (n : ℕ) : (unitri b x)^n = unitri b (n*x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,u_add]

lemma u_map (f : R →+* S) (b : Bool) (x : R) :
    SpecialLinearGroup.map f (unitri b x) = unitri b (f x) := by
  apply SpecialLinearGroup.ext
  intro i j
  rw [SpecialLinearGroup.map_apply_coe]
  cases b <;> fin_cases i <;> fin_cases j <;> simp [unitri]

def basis (b : Bool) : Fin 2 := if b then 0 else 1

def vector (g : Two ℤ) (b : Bool) :=
  ((g.val) *ᵥ (fun _ => 1)) (basis b)

lemma u_action (b : Bool) (t : ℤ) (g : Two ℤ) :
    vector (unitri b t * g) b = vector g b + t * vector g (!b) ∧
    vector (unitri b t * g) (!b) = vector g (!b) := by
  unfold vector
  rw [SpecialLinearGroup.coe_mul,← mulVec_mulVec]
  generalize (g.val *ᵥ (fun _ => 1)) = z
  cases b <;> simp [basis,unitri,mulVec,dotProduct,Fin.sum_univ_two,add_comm]

def free (t : R) := FreeGroup.lift fun b => unitri b t

lemma free_injective {m : ℤ} (hm : 3 ≤ m) : Function.Injective (free m) := by
  have he (b s : Bool) : free m (letter b s) = unitri b (signed s m) := by
    cases s <;> simp [free,letter,signed,u_neg]
  refine ping _ vector hm (by simp [vector]) ?_ ?_
  · intro b s g
    rw [he,(u_action _ _ _).1]
    cases s <;> simp [signed]
  intro b s g
  rw [he,(u_action _ _ _).2]

lemma free_cast [CharZero R] {m : ℤ} (hm : 3 ≤ m) : Function.Injective (free (m:R)) := by
  have h : free (m:R) = (SpecialLinearGroup.map (Int.castRingHom R)).comp (free m) := by
    ext b : 1
    simp [free,u_map]
  rw [h]
  intro x y he
  apply free_injective hm
  apply SpecialLinearGroup.ext
  intro i j
  exact (Int.cast_injective (α:=R)) (congrArg (fun z : Two R => z.val i j) he)

end PadicBetti.Power
