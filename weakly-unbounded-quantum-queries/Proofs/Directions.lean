module

public import Proofs.Tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Testing linearity with linear workspace per coordinate direction.
A cyclic permutation lets us check constancy of the whole derivative
without ever addressing a bit twice in the same query. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {A J I V : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype V] [Nonempty V]

theorem cycle_exists (V : Type) [Fintype V] [Nonempty V] :
    ∃ τ : Equiv.Perm V, ∀ f : V → Bit, (∀ x, f (τ x) = f x) → ∀ x y, f x = f y := by
  let n := Fintype.card V
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : V ≃ ZMod n := Fintype.equivOfCardEq (ZMod.card n).symm
  let τ := (e.trans (Equiv.addRight 1)).trans e.symm
  refine ⟨τ,fun f h => ?_⟩
  have aux (k : ℕ) : f (e.symm k) = f (e.symm 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := h (e.symm (k:ZMod n))
      simp [τ] at he
      rw [Nat.cast_succ,he,ih]
  have z (x : V) : f x = f (e.symm 0) := by simpa using aux (e x).val
  exact fun x y => (z x).trans (z y).symm

def delta (f : Cube J → Bit) (i : J) (x : Cube J) :=
  f (x + Pi.single i 1) + f x

theorem additive {f : Cube J → Bit} (h : f 0 = 0)
    (hd : ∀ i x y, delta f i x = delta f i y) :
    ∀ x y, f (x+y) = f x + f y := by
  have step (i : J) (x : Cube J) (b : Bit) :
      f (x + Pi.single i b) = f x + f (Pi.single i b) := by
    rcases bit_cases b with rfl|rfl
    · simp [h]
    have he := hd i x 0
    simp only [delta,zero_add,h,add_zero] at he
    rw [← he,add_left_comm,bit_double,add_zero]
  intro x y
  suffices ∀ s : Finset J, f (x + ∑ i ∈ s, Pi.single i (y i)) =
      f x + f (∑ i ∈ s, Pi.single i (y i)) by simpa only [Finset.univ_sum_single y] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [h]
  | insert j s hj ih =>
    rw [sum_insert hj,add_comm (Pi.single _ _),← add_assoc,step,ih,step,add_assoc]

variable (p : I → Cube J → A)

def direction (i : J) (x : Cube A) : Prop :=
  ∀ l y z, delta (x ∘ p l) i y = delta (x ∘ p l) i z

omit [Fintype I] in
theorem valid_iff (x : Cube A) : (dots J).valid p x ↔
    (∀ l, x (p l 0) = 0) ∧ (∀ i, direction p i x) := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun l => (ha l _).trans (Form.zero' _ _),?_⟩
    intro i l y z
    simp only [delta,Function.comp_apply,ha l,Form.add']
    rw [add_comm _ ((dots J).dot (a l) (Pi.single i 1)),add_assoc,bit_double,add_zero,
      add_comm _ ((dots J).dot (a l) (Pi.single i 1)),add_assoc,bit_double,add_zero]
  rintro ⟨h,hh⟩
  have he (l) := (dots J).linear_character (x ∘ p l) (additive (h l) (fun i => hh i l))
  choose a ha using he
  exact ⟨a,ha⟩

variable [Nonempty I] (hp : Function.Injective (Function.uncurry p))

include hp in
theorem direction_test (i : J) :
    Verifies (2*Fintype.card (I × Cube J)+1) 4 (1/Fintype.card (I × Cube J)) (direction p i) := by
  obtain ⟨τ,hτ⟩ := cycle_exists (Cube J)
  let a := Pi.single i (1:Bit) (M:=fun _ => Bit)
  let b (g : Equiv.Perm (Cube J)) (v : I × Cube J) := p v.1 (g v.2)
  have inj (g) : Function.Injective (b g) := by
    intro v w h
    have e : (v.1,g v.2) = (w.1,g w.2) := hp h
    exact Prod.ext (Prod.mk.inj e).1 (g.injective (Prod.mk.inj e).2)
  let G := τ.trans (Equiv.addRight a)
  have ht := ((((checks.first _ (inj (Equiv.refl _))).more _ (inj (Equiv.addRight a))).more _
    (inj τ)).more _ (inj G)).test
  have he : direction p i = fun x => ∀ j : I × Cube J,
      x (b G j)+(x (b τ j)+(x (b (Equiv.addRight a) j)+x (b (Equiv.refl _) j)))=0 := by
    funext x;apply propext
    have eq (l : I) (y : Cube J) :
        x (b G (l,y))+(x (b τ (l,y))+(x (b (Equiv.addRight a) (l,y))+x (b (Equiv.refl _) (l,y)))) =
        delta (x ∘ p l) i (τ y) + delta (x ∘ p l) i y := by rw [← add_assoc];rfl
    constructor
    · rintro h ⟨l,y⟩
      rw [eq,h l _ y,bit_double]
    intro h l
    apply hτ
    intro y
    have hz := h (l,y)
    rw [eq,bitForm.eq_iff] at hz
    exact hz
  rw [he];exact ht

end WeakQueries
