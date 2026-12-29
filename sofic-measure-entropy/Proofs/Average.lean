module

public import Proofs.Short
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Finset

def χ (a : F) : ℚ := if a = 0 then 1 else -1

@[simp] lemma χ_zero : χ 0 = 1 := ite_eq_left rfl

lemma χ_add (x y : F) : χ (x+y) = χ x * χ y := by
  have hh : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rcases hh x with rfl | rfl <;> rcases hh y with rfl | rfl <;>
    simp [χ,show (1:F)+1=0 by decide]

lemma χ_sub (x y : F) : χ (x-y) = χ x * χ y := by
  have hh : ∀ a : F, -a = a := by decide
  rw [sub_eq_add_neg,hh,χ_add]

def avg {A : Type} [Fintype A] (f : A → ℚ) : ℚ := (∑ x, f x) / Fintype.card A

lemma avg_const {A : Type} [Fintype A] [Nonempty A] (u : ℚ) :
    avg (fun _ : A => u) = u := by
  simp [avg,mul_comm (Fintype.card A : ℚ),Fintype.card_ne_zero]

lemma avg_perm {A : Type} [Fintype A] (e : Equiv.Perm A) (f g : A → ℚ)
    (h : ∀ a, f a = g (e a)) : avg f = avg g := by
  unfold avg
  rw [Fintype.sum_equiv e f g h]

lemma avg_smul {A : Type} [Fintype A] (f : A → ℚ) (c : ℚ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg,← Finset.mul_sum,mul_div_assoc]

lemma avg_add {A : Type} [Fintype A] (f g : A → ℚ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg,Finset.sum_add_distrib,add_div]

lemma orthogonal {A : Type} [AddCommGroup A] [Module F A]
    (D : Submodule F A) [Fintype D] (u : Module.Dual F A) :
    avg (fun x : D => χ (u x.val)) = if ∀ a ∈ D, u a = 0 then 1 else 0 := by
  split
  next h =>
    simp only [fun x : D => h _ x.property,χ_zero]
    exact avg_const _
  next h =>
    simp only [not_forall] at h
    obtain ⟨a,ha,he⟩ := h
    let x : D := ⟨a,ha⟩
    let f : D → ℚ := fun y => χ (u y.val)
    have hneg : avg (fun y => (-1) * f y) = avg f := by
      refine avg_perm (Equiv.addLeft x) _ _ (fun y => ?_)
      change -1 * χ (u y.val) = χ (u (a+y.val))
      rw [map_add,χ_add,show χ (u a) = -1 from ite_eq_right he]
    rw [avg_smul,neg_one_mul] at hneg
    exact neg_eq_self.mp hneg

variable {X Y B W : Type} [Fintype W] [Fintype X] [Fintype Y] [Fintype B]
variable {S : System X Y B W} {C Δ d : ℕ}

namespace System

variable (S)

/-- Expectation under a uniform coefficient in the coset a+V followed
by a conditionally uniform solution of the system at that coefficient. -/
def law (a : Bits B) (f : Bits B → Bits Y → Bits W → ℚ) : ℚ :=
  avg fun b : S.V => avg fun t : S.solutions (a+b.val) => f (a+b.val) t.val.1.val t.val.2

def fourier (w : Form B) (u : Form Y) (v : Form W) (b : Bits B) (y : Bits Y) (z : Bits W) :=
  χ (w b + (u y - v z))

omit [Fintype X] [Fintype B] in
lemma coefficient (w : Form B) (u : Form Y) (v : Form W) (b : Bits B) :
    avg (fun t : S.solutions b => fourier w u v b t.val.1.val t.val.2) =
      χ (w b) * (if S.kills b u v then 1 else 0) := by
  simp only [fourier,χ_add]
  rw [avg_smul]
  exact congrArg (χ (w b) * ·) (orthogonal (S.solutions b) (S.probe u v))

end System

open SoficEntropy.System

theorem same_fourier (h : Bounds S C Δ d) (I : Finset Y) (J : Finset W) (K : Finset B)
    (hy : I.card + Δ * (C * J.card) < d)
    (hb : K.card + Δ * (C * J.card) < d)
    (w : Form B) (u : Form Y) (v : Form W)
    (hw : reads K w) (hu : reads I u) (hv : reads J v) :
    S.law 0 (fourier w u v) = S.law S.star (fourier w u v) := by
  obtain ⟨a,ha,he⟩ := h.shift I J K hy hb u v hu hv
  unfold law
  refine avg_perm (Equiv.subRight a) _ _ (fun b => ?_)
  refine (S.coefficient w u v (0+b.val)).trans (Eq.trans ?_ (S.coefficient w u v (S.star+(b-a).val)).symm)
  have hw' : w b.val = w (S.star+(b-a).val) := by
    apply hw
    intro i hi
    change b.val i = S.star i + (b.val i - a.val i)
    rw [ha i hi,add_sub_cancel]
  rw [zero_add,hw',he]

end SoficEntropy
