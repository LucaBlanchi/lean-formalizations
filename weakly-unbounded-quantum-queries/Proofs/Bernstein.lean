module

public import Proofs.Promise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simultaneous Bernstein–Vazirani measurements and learning all bits. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {V A I : Type} [AddCommGroup V] [Fintype V] [Fintype I] [DecidableEq I] {q : ℕ}

namespace Form
variable (L : Form V)

def wave (a : V) := L.transform (unitAt a)

theorem wave_value (a i : V) : L.wave a i = sign (L.dot i a)/Real.sqrt (Fintype.card V) :=
  L.at_unit _ _

theorem wave_norm (a : V) : inner (L.wave a) (L.wave a) = 1 :=
  (L.walsh.preserve _ _).trans (unit_norm _)

theorem modulate (a b : V) :
    (fun i => sign (L.dot a i)*L.wave b i) = L.wave (a+b) := by
  ext i
  rw [L.wave_value,L.wave_value,L.add',sign_add,L.symm a,mul_div_assoc]

theorem wave_read (a : V) : L.walsh.act (L.wave a) = unitAt a := L.recover _

def entries (addr : I → V → Option A) (z : I → V) : Path A (Fintype.card I) :=
  fun i => addr ((Fintype.equivFin I).symm i) (z ((Fintype.equivFin I).symm i))

theorem parallel_learn (addr : I → V → Option A) (f : (I → V) → Bit) :
    ∃ p, parallel A (Fintype.card I) p ∧
      ∀ x a, (∀ i y, address x (addr i y) = sign (L.dot (a i) y)) → p x = sign (f a) := by
  let G := L.array I
  let v (x : Cube A) (i : I → V) := phase (entries addr i) x * G.wave 0 i
  let u := fun x => G.walsh.act (v x)
  let w := fun x => (Gate.diagonal f).act (u x)
  have hu : Batch A (I → V) (Fintype.card I) u :=
    ⟨G.wave 0,entries addr,G.walsh,G.wave_norm 0,fun _ => rfl⟩
  have hw : Batch A (I → V) (Fintype.card I) w :=
    ⟨G.wave 0,entries addr,G.walsh.thenGate (Gate.diagonal f),G.wave_norm 0,fun _ => rfl⟩
  refine ⟨fun x => inner (u x) (w x),Mix.pure ⟨I → V,inferInstance,u,w,hu,hw,rfl⟩,?_⟩
  intro x a hx
  have eq (z : I → V) : phase (entries addr z) x = sign (G.dot a z) := by
    change ∏ i, address x (entries addr z i) = sign (∑ i, L.dot (a i) (z i))
    rw [sign_sum]
    exact Fintype.prod_equiv (Fintype.equivFin I).symm _ _ fun _ => hx _ _
  have hv : v x = G.wave a := by
    unfold v
    simp only [eq]
    simpa using G.modulate a 0
  have h : u x = unitAt a := by unfold u; rw [hv,G.wave_read]
  change inner (u x) (w x) = _
  rw [h,inner_unit]
  change sign (f a)*u x a = _
  rw [h]
  simp [unitAt]

theorem parallel_tables [Nonempty I] (addr : I → V → A) (f : (I → V) → Bit)
    (hq : 3 ≤ Fintype.card I) :
    feasible (parallel A) (L.target addr f) (Fintype.card I) (probability I V) := by
  obtain ⟨p,hp,he⟩ := L.parallel_learn (fun i y => some (addr i y)) f
  have h := remove_promise (P:=interfere (Batch A)) (addr:=addr) (L:=L) (f:=f)
    (by norm_num : (0:ℝ) < 1) le_rfl hq (fun _ h => h) (fun _ => parallel_adaptive) hp
    (by intro x a hx;rw [mul_one];exact he x a (by intro i y;rw [address,hx i]))
  rwa [mul_one] at h

end Form

theorem parallel_all [Fintype A] (f : Cube A → Bit) :
    parallel A (Fintype.card A) (fun x => sign (f x)) := by
  obtain ⟨p,hp,he⟩ := bitForm.parallel_learn
    (fun i y => if y = 0 then none else some i) f
  have eq : p = fun x => sign (f x) := by
    funext x
    apply he
    intro i y
    rcases bit_cases y with rfl|rfl
    · simp [address]
    simp [address,bitForm]
  rwa [← eq]

end WeakQueries
