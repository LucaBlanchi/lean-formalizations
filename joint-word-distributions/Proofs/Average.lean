module
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace WordTests
open Finset Function
open scoped BigOperators

variable {X Y G H : Type} [Finite X] [Finite Y]

def avg (f : X → ℝ) : ℝ := by
  letI := Fintype.ofFinite X
  exact 𝔼 x, f x

def total (f : X → ℝ) : ℝ := by
  letI := Fintype.ofFinite X
  exact ∑ x, f x

theorem avg_sum [u : Fintype X] (f : X → ℝ) :
    avg f = (∑ x, f x) / Nat.card X := by
  unfold avg
  rw [show Fintype.ofFinite X = u from Subsingleton.elim _ _,Fintype.expect_eq_sum_div_card,Nat.card_eq_fintype_card]

theorem total_sum [Fintype X] (f : X → ℝ) :
    total f = ∑ x, f x := by
  unfold total
  congr; exact Subsingleton.elim _ _

theorem avg_total (f : X → ℝ) : avg f = total f / Nat.card X := by
  let := Fintype.ofFinite X
  rw [avg_sum,total_sum]

theorem total_avg [Nonempty X] (f : X → ℝ) : total f = Nat.card X * avg f := by
  rw [avg_total,mul_div_cancel₀ _ (by exact_mod_cast Nat.card_pos.ne')]

@[simp] theorem avg_const [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  let := Fintype.ofFinite X
  exact Fintype.expect_const c

theorem avg_congr {f g : X → ℝ} (e : ∀ x, f x = g x) : avg f = avg g :=
  congrArg avg (funext e)

theorem avg_equiv (e : X ≃ Y) (f : X → ℝ) (g : Y → ℝ) (h : ∀ x, f x = g (e x)) :
    avg f = avg g := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  exact Fintype.expect_equiv e f g h

theorem avg_comm (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg fun x => f x y) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  exact expect_comm _ _ f

theorem avg_mul (f : X → ℝ) (c : ℝ) : avg (fun x => f x * c) = avg f * c := by
  let := Fintype.ofFinite X
  exact (expect_mul _ _ _).symm

theorem mul_avg (c : ℝ) (f : X → ℝ) : avg (fun x => c * f x) = c * avg f := by
  simp only [mul_comm c,avg_mul]

theorem avg_sum_comm {ι : Type} (s : Finset ι) (f : X → ι → ℝ) :
    avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, avg (fun x => f x i) := by
  let := Fintype.ofFinite X
  simp only [avg_sum,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]

variable [Group G] [Group H] [Finite G] [Finite H]

theorem right (f : G → ℝ) (a : G) : avg (fun x => f (x*a)) = avg f :=
  avg_equiv (Equiv.mulRight a) _ _ (fun _ => rfl)

theorem left (a : G) (f : G → ℝ) : avg (fun x => f (a*x)) = avg f :=
  avg_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)

theorem uniform (π : G →* H) (h : Surjective π) (f : H → ℝ) :
    avg (fun x => f (π x)) = avg f := by
  have eq (b : H) : avg (fun x => f (π x * b)) = avg (fun x => f (π x)) := by
    obtain ⟨a,rfl⟩ := h b
    simpa only [map_mul] using right (fun x => f (π x)) a
  simpa only [eq,left,avg_const] using avg_comm (fun x b => f (π x * b)) |>.symm

def lift {G H : Type} [Group G] [Group H] (r : ℕ) (π : G →* H) :
    (Fin r → G) →* (Fin r → H) where
  toFun x i := π (x i)
  map_one' := funext (fun _ => map_one π)
  map_mul' x y := funext (fun i => map_mul π (x i) (y i))

omit [Finite G] [Finite H] in
theorem lift_onto {π : G →* H} (h : Surjective π) (r : ℕ) : Surjective (lift r π) := by
  intro y
  choose x hx using fun i => h (y i)
  exact ⟨x,funext hx⟩

def δ (x : G) : ℝ := by classical exact if x = 1 then 1 else 0

omit [Finite G] in
@[simp] theorem δ_one : δ (1 : G) = 1 := by simp [δ]

omit [Finite G] [Finite H] in
theorem δ_map {π : G →* H} (h : Injective π) (x : G) : δ (π x) = δ x := by
  have he : π x = 1 ↔ x = 1 := by rw [← map_one π,h.eq_iff]
  unfold δ; split_ifs <;> first | rfl | tauto

theorem avg_δ : avg (δ (G := G)) = 1 / Nat.card G := by
  classical
  let := Fintype.ofFinite G
  simp [avg_sum,δ]

end WordTests
