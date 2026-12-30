module
public import Proofs.Bands.Phrase

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}
variable {k l r : Bool} {z z' : PushoutI φ} {t : I}
  {S S' : ∀ i, Word I (A i)} {T T' : Bool → List I}

def bar (i : Bool) (x y : I) (a : A i) : Run I A :=
  ⟨i,x,y,[⟨x,y,a,true⟩],⟨rfl,rfl⟩,by simp [degree]⟩

lemma bar_ready (i : Bool) (x y : I) (a : A i) (h : a ∉ (φ i).range) :
    ready φ (bar i x y a) := by
  intro e
  apply False.elim
  exact h (by change wt [⟨x,y,a,true⟩] ∈ (φ i).range at e; simpa using e)

def one (i : Bool) (x y : I) (a : A i) := fun p => takeSide (A := A) p (bar i x y a)

lemma start_leg (i : Bool) (x y : I) (a : A i) (h : ¬ (l = true ∧ r = true)) :
    Travels φ i i x y l r (PushoutI.of i a) (one (A := A) i x y a) (fun _ => []) := by
  refine ⟨[bar i x y a],by simp,⟨rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
  · cases l <;> cases r <;> simp [guard] at *
  · simp only [value_cons,value_nil,mul_one,place,bar]
    change PushoutI.of i (a * 1) = _
    rw [mul_one]
  · intro k; simp [one]
  intro k; simp [lastPort,bar]

lemma prepend (a : A i) (e : l = true → a ∉ (φ i).range)
    (h : Travels φ (!i) j y t true false z S T) :
    Travels φ i j x t l false (PushoutI.of i a * z)
      (fun p => one (A := A) i x y a p ++ S p) (fun p => lastPort p i y ++ T p) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨bar i x y a :: w,by simp,⟨rfl,rfl,hw.walk⟩,
    guard_prepend _ hw.ne hw.safe (fun hl => bar_ready _ _ _ _ (e hl)),?_,?_,?_⟩
  · rw [value_cons,hw.prod]
    change PushoutI.of i (a * 1) * z = _
    rw [mul_one]
  · intro p; exact (hw.items p).append_left _
  intro p
  rw [tips_cons,append_assoc]
  have := hw.turns p
  by_cases he : i=p <;> simp [bar,lastPort,he] at * <;> assumption

lemma postpend (a : A i) (e : r = true → a ∉ (φ i).range)
    (h : Travels φ j (!i) t y false true z S T) :
    Travels φ j i t x false r (z * PushoutI.of i a)
      (fun p => S p ++ one (A := A) i y x a p) (fun p => T p ++ lastPort p (!i) y) := by
  obtain ⟨w,hw⟩ := h
  have he := hw.walk
  rw [Bool.not_not] at he
  refine ⟨w++[bar i y x a],by simp,he.join ⟨rfl,rfl,rfl,rfl⟩,
    guard_append _ hw.ne hw.safe (fun hr => bar_ready _ _ _ _ (e hr)),?_,?_,?_⟩
  · rw [value_append,hw.prod,value_cons,value_nil,mul_one]
    change z * PushoutI.of i (a * 1) = _
    rw [mul_one]
  · intro p; rw [stock_append,stock_cons,stock_nil,append_nil];exact (hw.items p).append_right _
  intro p
  rw [tips_append,tips_cons,tips_nil]
  exact (hw.turns p).append_right _

end DiagonalAmalgam.Bands
