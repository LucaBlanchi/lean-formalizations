module

public import Proofs.Angles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two consecutive stretches of free and linear right tables in Section 4. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} 


abbrev Seq (r s : ℕ) := Fin r ⊕ Fin s
abbrev Lab (r s : ℕ) := Seq r s ⊕ Fin s
abbrev Addr (r s : ℕ) (V : Type) := (Lab r s ⊕ Fin r) × V

def addr (i : Lab r s) (x : V) : Addr r s V := (.inl i, x)
def raw (i : Fin r) (x : V) : Addr r s V := (.inr i, x)

def acc (a : Fin r → V) (i : Fin r) := before a (i.val+1)
def later (a : Fin r → V) (b : Fin s → V) (i : Fin s) := acc b i + before a r
def pref (a : Seq r s → V) : Seq r s → V :=
  Sum.elim (acc (a ∘ Sum.inl)) (later (a ∘ Sum.inl) (a ∘ Sum.inr))

def evaluate (x : Cube (Addr r s V)) (z : Seq r s → V) : Bit :=
  (∑ i, x (raw i (z (.inl i)))) + ∑ j, x (addr (.inr j) (z (.inr j)))

def fn (L : Form V) (x : Cube (Addr r s V)) : Bit :=
  if h : L.valid addr x then evaluate x (pref (h.choose ∘ Sum.inl)) else 1

omit [Fintype V] in
theorem answer {L : Form V} {x : Cube (Addr r s V)} {a : Lab r s → V}
    (h : L.labels addr x a) : fn L x = evaluate x (pref (a ∘ Sum.inl)) := by
  have v : L.valid addr x := ⟨a,h⟩
  rw [fn,dite_eq_left v,Form.labels.unique v.choose_spec h]

omit [Fintype V] in
theorem acc_inj : Function.Injective (acc (V:=V) (r:=r)) := by
  intro a b h
  ext i
  have he : before a i.val = before b i.val := by
    by_cases hz : i.val=0
    · simp [hz]
    simpa [acc,Nat.sub_add_cancel (by omega : 1 ≤ i.val)] using congrFun h ⟨i.val-1,by omega⟩
  have hu := congrFun h i
  rw [acc,acc,before_step,before_step,he] at hu
  exact add_right_cancel hu

omit [Fintype V] in
theorem later_inj (a : Fin r → V) : Function.Injective (later (s:=s) a) := by
  intro b c h
  exact acc_inj (funext fun i => add_right_cancel (congrFun h i))

omit [Fintype V] in
theorem pref_inj : Function.Injective (pref (V:=V) (r:=r) (s:=s)) := by
  intro a b h
  have hu : a ∘ Sum.inl = b ∘ Sum.inl := acc_inj (funext fun i => congrFun h (.inl i))
  have hv : later (a ∘ Sum.inl) (a ∘ Sum.inr) = later (b ∘ Sum.inl) (b ∘ Sum.inr) :=
    funext fun i => congrFun h (.inr i)
  rw [hu] at hv
  funext i
  cases i with
  | inl i => exact congrFun hu i
  | inr i => exact congrFun (later_inj _ hv) i

def linear (L : Form V) (a b : Seq r s → V) : Cube (Addr r s V) :=
  fun i => L.dot (Sum.elim (Sum.elim a (b ∘ Sum.inr)) (b ∘ Sum.inl) i.1) i.2

omit [Fintype V] in
theorem lin_ans (L : Form V) (a b : Seq r s → V) :
    fn L (linear L a b) = (L.array (Seq r s)).dot (pref a) b := by
  rw [answer (a:=Sum.elim a (b ∘ Sum.inr)) (fun _ _ => rfl)]
  simp [evaluate,linear,raw,addr,Form.array,Fintype.sum_sum_type,Function.comp_def,L.symm (b _)]

def restriction (L : Form V) (r s : ℕ) :
    Flat (L.array (Seq r s)) (fn (r:=r) (s:=s) L) where
  input := linear L
  perm := pref
  extra := fun _ => 0
  inj := pref_inj
  answer a b := by rw [lin_ans,zero_add]
  raw i := by
    rcases i with ⟨((i|i)|i),x⟩
    · exact ⟨Pi.single i x,0,fun a b => by rw [L.single,Form.zero,add_zero,L.symm x];rfl⟩
    · exact ⟨0,Pi.single (.inr i) x,fun a b => by rw [L.single,Form.zero,zero_add,L.symm x];rfl⟩
    · exact ⟨0,Pi.single (.inl i) x,fun a b => by rw [L.single,Form.zero,zero_add,L.symm x];rfl⟩

end WeakQueries.Window
