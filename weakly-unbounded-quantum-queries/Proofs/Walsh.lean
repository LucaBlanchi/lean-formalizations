module

public import Proofs.Simulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Walsh transforms on Boolean vectors and arrays of vectors. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

structure Form (V : Type) [AddCommGroup V] where
  dot : V → V → Bit
  symm : ∀ a b, dot a b = dot b a
  add : ∀ a b c, dot (a+b) c = dot a c + dot b c
  dual : ∀ a, a ≠ 0 → ∃ b, dot a b = 1
  twice : ∀ a : V, a+a = 0

def bitForm : Form Bit where
  dot a b := a*b
  symm := mul_comm
  add := add_mul
  dual a ha := ⟨1,by rw [mul_one];exact (bit_cases a).resolve_left ha⟩
  twice := bit_double

namespace Form

variable {V A I : Type} [AddCommGroup V] [Fintype I] (L : Form V)

@[simp] theorem zero (v : V) : L.dot 0 v = 0 := by
  have := L.add 0 0 v
  rwa [zero_add,bit_double] at this

@[simp] theorem zero' (v : V) : L.dot v 0 = 0 := by rw [L.symm,L.zero]

theorem add' (a b c : V) : L.dot a (b+c) = L.dot a b+L.dot a c := by
  rw [L.symm,L.add,L.symm b,L.symm c]

include L in
theorem eq_iff (a b : V) : a+b = 0 ↔ a=b := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (L.twice b).symm)
  rintro rfl
  exact L.twice _

def array (I : Type) [Fintype I] : Form (I → V) where
  dot a b := ∑ i, L.dot (a i) (b i)
  symm a b := sum_congr rfl fun _ _ => L.symm _ _
  add a b c := by simp only [Pi.add_apply,L.add,sum_add_distrib]
  dual a ha := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    obtain ⟨x,hx⟩ := L.dual _ hi
    refine ⟨Pi.single i x,?_⟩
    rw [sum_eq_single i]
    · rw [Pi.single_eq_same,hx]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,L.zero']
    simp
  twice a := funext fun i => L.twice (a i)

theorem single (i : I) (x : V) (a : I → V) [DecidableEq I] :
    (L.array I).dot (Pi.single i x) a = L.dot x (a i) := by
  change ∑ j, L.dot ((Pi.single i x : I → V) j) (a j) = _
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,L.zero]
  simp

variable [Fintype V]

theorem orthogonal (a : V) : ∑ i, sign (L.dot a i) =
    if a = 0 then (Fintype.card V:ℝ) else 0 := by
  by_cases h : a = 0
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨b,hb⟩ := L.dual a h
  have hh := Equiv.sum_comp (Equiv.addLeft b) (fun i => sign (L.dot a i))
  simp only [Equiv.coe_addLeft,L.add',sign_add,hb,sign_one,neg_one_mul,sum_neg_distrib] at hh
  linarith

theorem ortho (a b : V) : ∑ i, sign (L.dot a i)*sign (L.dot b i) =
    if a = b then (Fintype.card V:ℝ) else 0 := by
  simp only [← sign_add,← L.add,L.orthogonal,L.eq_iff]

def transform : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u i := (∑ j, sign (L.dot i j)*u j)/Real.sqrt (Fintype.card V)
  map_add' u v := by ext;simp [mul_add,sum_add_distrib,add_div]
  map_smul' c u := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_div_assoc,mul_sum]
    exact congrArg (· / Real.sqrt (Fintype.card V)) (sum_congr rfl fun j _ => mul_left_comm _ _ _)

theorem at_unit (a i : V) :
    L.transform (unitAt a) i = sign (L.dot i a)/Real.sqrt (Fintype.card V) := by
  change (∑ j, sign (L.dot i j)*unitAt a j)/_ = _
  simp [unitAt]

theorem adjoint (u v : V → ℝ) : inner (L.transform u) v = inner u (L.transform v) := by
  change ∑ i, ((∑ j, sign (L.dot i j)*u j)/Real.sqrt (Fintype.card V))*v i =
    ∑ i, u i*((∑ j, sign (L.dot i j)*v j)/Real.sqrt (Fintype.card V))
  simp only [div_mul_eq_mul_div,← mul_div_assoc,sum_mul,mul_sum,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [L.symm];ring

theorem recover (a : V) : L.transform (L.transform (unitAt a)) = unitAt a := by
  ext i
  change (∑ j, sign (L.dot i j)*L.transform (unitAt a) j)/_ = _
  have e (j) : L.transform (unitAt a) j = sign (L.dot a j)/Real.sqrt (Fintype.card V) :=
    by rw [L.at_unit,L.symm]
  simp only [e,← mul_div_assoc,← sum_div,L.ortho,div_div,
    Real.mul_self_sqrt (Nat.cast_nonneg _),unitAt]
  split <;> simp [Fintype.card_ne_zero]

theorem double (u : V → ℝ) : L.transform (L.transform u) = u := by
  ext i
  rw [← inner_unit i (L.transform (L.transform u)),← L.adjoint,← L.adjoint,L.recover,inner_unit]

def walsh : Gate V where
  act := L.transform
  preserve u v := by rw [L.adjoint,L.double]

end Form

def dots (A : Type) [Fintype A] : Form (Cube A) := bitForm.array A

theorem cube_card (A : Type) [Fintype A] [DecidableEq A] :
    Fintype.card (Cube A) = 2^Fintype.card A := by
  rw [Fintype.card_fun,ZMod.card]

end WeakQueries
