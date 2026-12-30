module
public import Proofs.Shift.Action

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

lemma gcd_scale (k : ℕ) (v : Plane) : gcd (k • v) = k * gcd v := by
  rcases v with ⟨x,y⟩
  simp [gcd,Int.gcd,Int.natAbs_mul,Nat.gcd_mul_left]

lemma gcd_neg (v : Plane) : gcd (-v) = gcd v := by simp [gcd,Int.gcd]

lemma congruent (x : P) (v : Plane) :
    (act x v).1 % 3 = v.1 % 3 ∧ (act x v).2 % 3 = v.2 % 3 := by
  induction x using FreeGroup.induction_on generalizing v with
  | one => simp [act_one]
  | of b => cases b <;> simp [act_of,up,low]
  | inv_of b _ => cases b <;> simp [act_inv,up,low]
  | mul x y h k =>
    rw [act_mul,(h _).1,(h _).2]
    exact k _

def primitive (v : Plane) := (v.1 / gcd v,v.2 / gcd v)
lemma scale_primitive (v : Plane) : gcd v • primitive v = v := by
  ext <;> simp only [primitive,nsmul_eq_mul]
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)

lemma oriented (v : Plane) (h : v ≠ 0) : gcd (primitive v) = 1 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ((gcd_zero _).not.mpr h))
  rw [← gcd_scale,scale_primitive,mul_one]

lemma map_primitive (A : Plane ≃+ Plane) (v : Plane) :
    primitive (A v) = A (primitive v) := by
  by_cases hv : v = 0
  · have h : primitive 0 = 0 := by simp [primitive,Prod.mk_zero_zero]
    rw [hv,map_zero,h,map_zero]
  apply nsmul_right_injective ((gcd_zero _).not.mpr hv)
  change gcd v • primitive (A v) = gcd v • A (primitive v)
  rw [← map_nsmul,scale_primitive,← gcd_auto A v,scale_primitive]

def dir (v : Plane) : Prop :=
  (primitive v).1 % 3 = 1 ∨ (primitive v).1 % 3 = 0 ∧ (primitive v).2 % 3 = 1
lemma dir_neg (v : Plane) (h : v ≠ 0) : dir (-v) ↔ ¬dir v := by
  have he : primitive (-v) = -primitive v := map_primitive (AddEquiv.neg _) v
  have hh : ¬ (3:ℕ) ∣ gcd (primitive v) := by rw [oriented v h];decide
  have hs : ¬ (3:ℤ) ∣ (primitive v).1 ∨ ¬ (3:ℤ) ∣ (primitive v).2 := by
    by_contra! e
    exact hh (Int.dvd_gcd e.1 e.2)
  simp only [dir,he,Prod.fst_neg,Prod.snd_neg]
  omega

lemma dir_act (x : P) (v : Plane) : dir (act x v) ↔ dir v := by
  simp only [dir,map_primitive,(congruent x _).1,(congruent x _).2]

lemma base_gcd : gcd base = 1 := by decide
lemma first_gcd : gcd e₁ = 1 := by decide
lemma last_gcd : gcd e₂ = 1 := by decide

end FiniteResidual.Shift
