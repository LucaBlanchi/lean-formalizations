module
public import Proofs.Numerals

public import Proofs.Element
public import Mathlib.Basic.Complex.Basic

/-! Complex-linear isometries, expectation values and phase queries. -/
@[expose] public section
noncomputable section
namespace ParityComposition

open Finset
open scoped Classical
variable {A W : Type} [Fintype W]

/-- Real part of the Hermitian product. Its diagonal is the squared norm. -/
def realPart (u v : W → ℂ) : ℝ :=
  ∑ i, ((u i).re * (v i).re + (u i).im * (v i).im)

structure UnitaryGate (W : Type) [Fintype W] where
  act : (W → ℂ) →ₗ[ℂ] (W → ℂ)
  preserve : ∀ u v, realPart (act u) (act v) = realPart u v


abbrev CCircuitFn (A W : Type) := Cube A → (W → ℂ) → W → ℂ

/-- Coordinate phase oracles in the eigenbasis of the bit flip. -/
inductive CCircuit (A W : Type) [Fintype W] : ℕ → CCircuitFn A W → Prop
  | start : CCircuit A W 0 (fun _ z => z)
  | free {q U} (h : CCircuit A W q U) (G : UnitaryGate W) :
      CCircuit A W q (fun x z => G.act (U x z))
  | query {q U} (h : CCircuit A W q U) (p : W → Option A) :
      CCircuit A W (q+1) (fun x z i => (letter x (p i) : ℂ)*U x z i)

def herm (u v : W → ℂ) : ℂ := ⟨realPart u v,realPart (Complex.I • u) v⟩

def celement (p : Vec (Cube A)) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A W) (a b : W → ℂ),
    CCircuit A W t U ∧ realPart a a = 1 ∧ realPart b b = 1 ∧
    ∀ x, herm b (U x a) = (p x : ℂ)

def cphase (f : Cube A → Bool) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A W) (a b : W → ℂ),
    CCircuit A W t U ∧ realPart a a = 1 ∧ realPart b b = 1 ∧
    ∀ x,U x a = (sign (f x):ℂ) • b

attribute [local instance] ParityComposition.twoAtLeastTwo in
def cdecision (f : Cube A → Bool) (ε : ℝ) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A W) (a : W → ℂ) (M : UnitaryGate W),
    CCircuit A W t U ∧ realPart a a = 1 ∧ (∀ u, M.act (M.act u) = u) ∧
    ∀ x,1-2*ε ≤ sign (f x)*realPart (U x a) (M.act (U x a))

def splitState (u : W → ℂ) : Bool × W → ℝ :=
  fun i => if i.1 then (u i.2).re else (u i.2).im

def joinState (u : Bool × W → ℝ) : W → ℂ := fun i => ⟨u (true,i),u (false,i)⟩

omit [Fintype W] in
@[simp] theorem join_split (u : W → ℂ) : joinState (splitState u) = u := rfl

omit [Fintype W] in
@[simp] theorem split_join (u : Bool × W → ℝ) : splitState (joinState u) = u := by
  funext ⟨b,i⟩
  cases b <;> rfl

theorem splitState_inner (u v : W → ℂ) : inner (splitState u) (splitState v) = realPart u v := by
  simp [inner,splitState,Fintype.sum_prod_type,realPart,sum_add_distrib]

omit [Fintype W] in
theorem split_mul (a : W → ℝ) (u : W → ℂ) :
    splitState (fun i => (a i : ℂ)*u i) = fun i => a i.2 * splitState u i := by
  funext ⟨b,i⟩
  cases b <;> simp [splitState]

def UnitaryGate.realify (U : UnitaryGate W) : Gate (Bool × W) where
  act :=
    { toFun := fun u => splitState (U.act (joinState u))
      map_add' := by
        intro u v
        have h : joinState (u+v) = joinState u + joinState v := rfl
        rw [h,map_add]
        funext ⟨b,i⟩
        cases b <;> rfl
      map_smul' := by
        intro c u
        have h : joinState (c • u) = (c:ℂ) • joinState u := by
          funext i; apply Complex.ext <;> simp [joinState]
        rw [h,map_smul]
        funext ⟨b,i⟩
        cases b <;> simp [splitState] }
  preserve u v := by
    change inner (splitState _) (splitState _) = _
    rw [splitState_inner,U.preserve,← splitState_inner,split_join,split_join]


variable [Fintype A] {q : ℕ}

theorem CCircuit.realify {U : CCircuitFn A W} (h : CCircuit A W q U) :
    Circuit A (Bool × W) q (fun x v => splitState (U x (joinState v))) := by
  induction h with
  | start => simp only [split_join]; exact .start
  | free _ G ih => exact ih.free G.realify
  | query _ p ih =>
    convert ih.query (Moment.address (fun i => p i.2)) using 1
    funext x v i
    rw [Moment.address_step,split_mul]

def extendState (u : W → ℝ) : W → ℂ := fun i => u i

theorem extend_realPart (u v : W → ℝ) : realPart (extendState u) (extendState v) = inner u v := by
  simp [realPart,inner,extendState]

def complexLift (U : Vec W →ₗ[ℝ] Vec W) : (W → ℂ) →ₗ[ℂ] (W → ℂ) :=
    { toFun := fun u i => ⟨U (fun j => (u j).re) i,U (fun j => (u j).im) i⟩
      map_add' := by
        intro u v
        have e (f : ℂ → ℝ) (h : ∀ a b, f (a+b) = f a + f b) :
            (fun j => f ((u+v) j)) = (fun j => f (u j)) + fun j => f (v j) :=
          funext fun _ => h _ _
        simp only [e Complex.re Complex.add_re,e Complex.im Complex.add_im,map_add]
        rfl
      map_smul' := by
        intro c u
        have r : (fun j => ((c • u) j).re) =
            c.re • (fun j => (u j).re) - c.im • (fun j => (u j).im) := by funext j; simp
        have i : (fun j => ((c • u) j).im) =
            c.re • (fun j => (u j).im) + c.im • (fun j => (u j).re) := by funext j; simp
        simp only [r,i,map_add,map_sub,map_smul]
        funext j; apply Complex.ext <;> simp }

def Gate.complexify (U : Gate W) : UnitaryGate W where
  act := complexLift U.act
  preserve u v := by
    let a (z : W → ℂ) := fun j => (z j).re
    let b (z : W → ℂ) := fun j => (z j).im
    unfold realPart
    rw [sum_add_distrib,sum_add_distrib]
    exact congrArg₂ (· + ·) (U.preserve (a u) (a v)) (U.preserve (b u) (b v))

theorem Gate.complex_act (U : Gate W) (u : W → ℝ) :
    U.complexify.act (extendState u) = extendState (U.act u) := by
  funext i; apply Complex.ext <;> simp [complexify,complexLift,extendState,← Pi.zero_def]

end ParityComposition
