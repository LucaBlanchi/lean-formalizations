module
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped BigOperators
namespace SimplexRemoval.AP
variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R] [Fintype R]

theorem uniform {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    (p : X → Y) (hp : ∀ a b, p (a+b) = p a + p b)
    (onto : Function.Surjective p) (f : Y → ℝ) :
    𝔼 x, f (p x) = 𝔼 y, f y := by
  have shift (y) : 𝔼 x, f (p x + y) = 𝔼 x, f (p x) := by
    obtain ⟨z,rfl⟩ := onto y
    exact Fintype.expect_equiv (Equiv.addRight z) _ _ fun x => by simp [hp]
  calc
    _ = 𝔼 y, 𝔼 x, f (p x + y) := by simp [shift]
    _ = 𝔼 x, 𝔼 y, f (p x + y) := expect_comm _ _ _
    _ = _ := by
      have e (x) : 𝔼 y, f (p x + y) = 𝔼 y, f y :=
        Fintype.expect_equiv (Equiv.addLeft (p x)) _ _ fun y => rfl
      simp [e]

def coord (c : J → R) (x : J → R) := ∑ j, c j * x j
def total (x : J → R) := ∑ j, x j
def form (c : J → R) (i : J) (x : J → R) := coord c x - c i * total x

omit [Fintype R] [DecidableEq J] in
theorem coord_add (c x y : J → R) : coord c (x+y) = coord c x + coord c y := by
  simp [coord,mul_add,sum_add_distrib]

omit [Fintype R] [DecidableEq J] in
theorem total_add (x y : J → R) : total (x+y) = total x + total y := by
  simp [total,sum_add_distrib]

omit [Fintype R] in
theorem coord_step (c : J → R) (i : J) (z : R) : coord c (Pi.single i z) = c i * z := by
  simp [coord,Pi.single_apply,mul_ite]

omit [Fintype R] in
theorem total_step (i : J) (z : R) : total (Pi.single i z) = z := by
  simp [total,Pi.single_apply]

omit [Fintype R] in
theorem omit_coordinate (c : J → R) (i : J) (x : J → R) (z : R) :
    form c i (x + Pi.single i z) = form c i x := by
  rw [form,coord_add,total_add,total_step,coord_step,form]; ring

/- Two consecutive coefficients give a split epimorphism, even when the
modulus is composite. -/
omit [Fintype R] in
theorem onto_pair {c : J → R} {i j : J} (hc : c j = c i + 1) :
    Function.Surjective (fun x => (coord c x,- total x)) := by
  rintro ⟨a,d⟩
  let z := a + c i * d
  refine ⟨Pi.single i (-d-z) + Pi.single j z,?_⟩
  simp only [coord_add,total_add,coord_step,total_step,hc,Prod.mk.injEq]
  unfold z; constructor <;> ring

theorem pair_uniform {c : J → R} {i j : J} (hc : c j = c i + 1) (g : R → R → ℝ) :
    𝔼 x, g (coord c x) (-total x) = 𝔼 a, 𝔼 d, g a d := by
  have e := uniform _ (fun x y => by
    simp [coord_add,total_add,add_comm]) (onto_pair hc) (fun u => g u.1 u.2)
  exact e.trans (by rw [← univ_product_univ,expect_product])

theorem form_uniform {c : J → R} {i j : J} (hc : c j = c i + 1) (k : J) (g : R → ℝ) :
    𝔼 x, g (form c k x) = 𝔼 a, g a := by
  have h (x) : form c k x = coord c x + c k * -total x := by simp [form,sub_eq_add_neg]
  simp only [h]
  rw [pair_uniform hc (fun a d => g (a + c k*d)),expect_comm]
  have e (d) : 𝔼 a, g (a+c k*d) = 𝔼 a, g a :=
    Fintype.expect_equiv (Equiv.addRight (c k*d)) _ _ fun a => rfl
  simp [e]

end SimplexRemoval.AP
