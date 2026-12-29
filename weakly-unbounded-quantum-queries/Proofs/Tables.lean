module

public import Proofs.Walsh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Linear tables. In particular there are no inputs outside the promise
that pass every linearity test. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {V A I : Type} [AddCommGroup V] [Fintype V] [Fintype I]

namespace Form

variable (L : Form V)

omit [Fintype V] in
theorem ext_dot {a b : V} (h : ∀ i, L.dot a i = L.dot b i) : a = b := by
  rw [← L.eq_iff]
  by_contra hn
  obtain ⟨i,hi⟩ := L.dual _ hn
  rw [L.add,h,bit_double] at hi
  exact zero_ne_one hi

theorem linear_character (f : V → Bit) (h : ∀ x y, f (x+y) = f x + f y) :
    ∃ a : V, ∀ i, f i = L.dot a i := by
  by_contra! hno
  let v (i : V) := sign (f i)
  have hz : L.transform v = 0 := by
    ext a
    obtain ⟨b,hb⟩ := hno a
    have ne := flip_sign _ _ hb
    let u (i : V) := sign (L.dot a i)*v i
    have neg (i : V) : u (b+i) = -u i := by
      unfold u v
      rw [h,L.add',sign_add,sign_add,ne,mul_mul_mul_comm,mul_neg,sign_mul,neg_one_mul]
    have eq := Equiv.sum_comp (Equiv.addLeft b) u
    simp only [Equiv.coe_addLeft,neg,sum_neg_distrib] at eq
    change (∑ i, u i)/_ = 0
    rw [show ∑ i, u i = 0 by linarith,zero_div]
  have hv := L.double v
  rw [hz,map_zero] at hv
  have he := congrFun hv 0
  change (0:ℝ) = sign (f 0) at he
  have hh := abs_sign (f 0)
  rw [← he,abs_zero] at hh
  exact zero_ne_one hh

def labels (addr : I → V → A) (x : Cube A) (a : I → V) : Prop :=
  ∀ i y, x (addr i y) = L.dot (a i) y

def valid (addr : I → V → A) (x : Cube A) := ∃ a, L.labels addr x a

variable {L} {addr : I → V → A} {x : Cube A} {a b : I → V}

omit [Fintype V] [Fintype I] in
theorem labels.unique (ha : L.labels addr x a) (hb : L.labels addr x b) : a = b :=
  funext fun i => L.ext_dot fun j => (ha i j).symm.trans (hb i j)

omit [Fintype V] [Fintype I] in
theorem labels.test (ha : L.labels addr x a) (i : I) (y z : V) :
    x (addr i y)+x (addr i z)+x (addr i (y+z)) = 0 := by
  rw [ha i,ha i,ha i,L.add',bit_double]

theorem detection (hn : ¬ L.valid addr x) :
    ∃ i y z, x (addr i y)+x (addr i z)+x (addr i (y+z)) ≠ 0 := by
  by_contra! h
  have aux (i : I) : ∃ a, ∀ j, x (addr i j) = L.dot a j := by
    refine L.linear_character (fun j => x (addr i j)) ?_
    intro y z
    exact (add_left_cancel ((h i y z).trans (bit_double _).symm))
  choose a ha using aux
  exact hn ⟨a,ha⟩

def target (L : Form V) (addr : I → V → A) (f : (I → V) → Bit) (x : Cube A) : Bit :=
  if h : L.valid addr x then f (Classical.choose h) else 1

omit [Fintype V] [Fintype I] in
theorem labels.answer (ha : L.labels addr x a) (f : (I → V) → Bit) :
    L.target addr f x = f a := by
  have hv : L.valid addr x := ⟨a,ha⟩
  rw [target,dite_eq_left hv,(Classical.choose_spec hv).unique ha]

end Form

variable {W : Type} [Fintype W] {q r : ℕ} {u : Cube A → W → ℝ} {p : Signal A}

theorem Run.batch (v : W → ℝ) (hv : inner v v = 1) (p : W → Path A q) :
    Run A W q (fun x i => phase (p i) x*v i) := by
  induction q with
  | zero => simpa [phase] using Run.start (A:=A) v hv
  | succ q ih =>
    simp only [phase_split,mul_assoc]
    exact (ih (fun i j => p i j.succ)).query (fun i => p i 0)

theorem Batch.run (h : Batch A W q u) : Run A W q u := by
  obtain ⟨v,p,U,hv,he⟩ := h
  rw [funext he]
  exact (Run.batch _ hv p).free U

theorem Batch.pad (h : Batch A W q u) (hl : q ≤ r) : Batch A W r u := by
  induction r,hl using Nat.le_induction with
  | base => exact h
  | succ r _ ih =>
    obtain ⟨v,p,U,hv,he⟩ := ih
    refine ⟨v,fun i => Fin.cons none (p i),U,hv,?_⟩
    intro x
    simp only [phase_cons,address,one_mul]
    exact he x

theorem parallel_adaptive (h : parallel A q p) : adaptive A q p := by
  apply Mix.map h
  rintro _ ⟨W,inst,u,v,hu,hv,rfl⟩
  exact .pure ⟨W,inst,u,v,hu.run,hv.run,rfl⟩

theorem parallel_pad (h : parallel A q p) (hl : q ≤ r) : parallel A r p := by
  apply Mix.map h
  rintro _ ⟨W,inst,u,v,hu,hv,rfl⟩
  exact .pure ⟨W,inst,u,v,hu.pad hl,hv.pad hl,rfl⟩

theorem adaptive_pad (h : adaptive A q p) (hl : q ≤ r) : adaptive A r p := by
  apply Mix.map h
  rintro _ ⟨W,inst,u,v,hu,hv,rfl⟩
  exact .pure ⟨W,inst,u,v,hu.pad hl,hv.pad hl,rfl⟩

theorem parallel_parity (a : Path A q) (b : Bit) :
    parallel A q (fun x => sign b*phase a x) := by
  let u := fun (_ : Cube A) (_ : Unit) => sign b
  let v := fun (x : Cube A) (_ : Unit) => phase a x
  have hu : Batch A Unit q u :=
    ⟨fun _ => sign b,fun _ _ => none,Gate.id _,by simp [inner],by
      intro x;ext;simp [u,Gate.id,phase,address]⟩
  have hv : Batch A Unit q v :=
    ⟨fun _ => 1,fun _ => a,Gate.id _,by simp [inner],by intro x;ext;simp [v,Gate.id]⟩
  exact .pure ⟨Unit,inferInstance,u,v,hu,hv,by ext;simp [u,v,inner]⟩

end WeakQueries
