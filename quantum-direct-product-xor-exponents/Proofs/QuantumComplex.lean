module

public import Proofs.Measurement
public import Mathlib.Basic.Complex.Basic

/-! Complex-linear isometries, expectation values and phase queries. -/
@[expose] public section
noncomputable section
namespace DirectProduct

open Finset
open scoped Classical
variable {A W : Type} [Fintype W]

/-- Real part of the Hermitian product. Its diagonal is the squared norm. -/
def overlap (u v : W → ℂ) : ℝ :=
  ∑ i, ((u i).re * (v i).re + (u i).im * (v i).im)

structure UnitaryGate (W : Type) [Fintype W] where
  act : (W → ℂ) →ₗ[ℂ] (W → ℂ)
  preserve : ∀ u v, overlap (act u) (act v) = overlap u v

inductive ComplexRun (A W : Type) [Fintype W] :
    ℕ → (Cube A → W → ℂ) → Prop
  | start (v : W → ℂ) (hv : overlap v v = 1) : ComplexRun A W 0 (fun _ => v)
  | free {q v} (h : ComplexRun A W q v) (U : UnitaryGate W) :
      ComplexRun A W q (fun x => U.act (v x))
  | query {q v} (h : ComplexRun A W q v) (p : W → Option A) :
      ComplexRun A W (q+1) (fun x w => (phase x (p w) : ℂ) * v x w)


variable {X Y : Type} {n q : ℕ}

def weight (z : ℂ) := z.re^2 + z.im^2

def complexSuccess (enc : X → Cube A) (R : X → Y → Prop)
    (v : Cube (Fin n × A) → W → ℂ) (o : W → Word Y n) (x : Word X n) :=
  ∑ w,if ∀ i,R (x i) (o w i) then weight (v (input enc x) w) else 0

inductive ComplexSearch (enc : X → Cube A) (R : X → Y → Prop) (n q : ℕ) :
    (Word X n → ℝ) → Prop
  | pure (W : Type) [Fintype W] (t : ℕ) (ht : t ≤ q) (v : Cube (Fin n × A) → W → ℂ)
      (hv : ComplexRun (Fin n × A) W t v) (o : W → Word Y n) :
      ComplexSearch enc R n q (complexSuccess enc R v o)
  | random (I : Type) [Fintype I] [Nonempty I] (f : I → Word X n → ℝ)
      (h : ∀ i,ComplexSearch enc R n q (f i)) : ComplexSearch enc R n q (mix f)

def ComplexDecision (enc : X → Cube A) (n q : ℕ) (f : Word X n → ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (u : Cube (Fin n × A) → W → ℂ) (o : W → ℝ),
    ComplexRun (Fin n × A) W q u ∧ (∀ i,o i*o i=1) ∧
    ∀ x,f x = ∑ i,o i*weight (u (input enc x) i)

def splitState (u : W → ℂ) : Bool × W → ℝ :=
  fun i => if i.1 then (u i.2).re else (u i.2).im

def joinState (u : Bool × W → ℝ) : W → ℂ := fun i => ⟨u (true,i),u (false,i)⟩

omit [Fintype W] in
@[simp] theorem join_split (u : W → ℂ) : joinState (splitState u) = u := rfl

omit [Fintype W] in
@[simp] theorem split_join (u : Bool × W → ℝ) : splitState (joinState u) = u := by
  funext ⟨b,i⟩
  cases b <;> rfl

theorem splitState_dot (u v : W → ℂ) : dot (splitState u) (splitState v) = overlap u v := by
  simp [dot,splitState,Fintype.sum_prod_type,overlap,sum_add_distrib]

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
    change dot (splitState _) (splitState _) = _
    rw [splitState_dot,U.preserve,← splitState_dot,split_join,split_join]

theorem ComplexRun.realify {v : Cube A → W → ℂ}
    (h : ComplexRun A W q v) : Pure A (Bool × W) q (fun x => splitState (v x)) := by
  induction h with
  | start v hv => exact .start _ (by rwa [splitState_dot])
  | free _ U ih => exact ih.free U.realify
  | query _ p ih =>
    simpa only [split_mul] using ih.query (fun i => p i.2)

def extendState (u : W → ℝ) : W → ℂ := fun i => u i

theorem extend_overlap (u v : W → ℝ) : overlap (extendState u) (extendState v) = dot u v := by
  simp [overlap,dot,extendState]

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
    unfold overlap
    rw [sum_add_distrib,sum_add_distrib]
    exact congrArg₂ (· + ·) (U.preserve (a u) (a v)) (U.preserve (b u) (b v))

theorem Gate.complex_act (U : Gate W) (u : W → ℝ) :
    U.complexify.act (extendState u) = extendState (U.act u) := by
  funext i; apply Complex.ext <;> simp [complexify,complexLift,extendState,← Pi.zero_def]

theorem Pure.complexify {v : Cube A → W → ℝ} (h : Pure A W q v) :
    ComplexRun A W q (fun x => extendState (v x)) := by
  induction h with
  | start v hv => exact .start _ (by rwa [extend_overlap])
  | free _ U ih => simpa only [Gate.complex_act] using ih.free U.complexify
  | query _ p ih =>
    convert ih.query p using 1
    funext x i
    simp [extendState]

variable {enc : X → Cube A} {R : X → Y → Prop} {f : Word X n → ℝ}

theorem search_equiv : ComplexSearch enc R n q f ↔ Search enc R n q f := by
  constructor
  · intro h
    induction h with
    | pure I t ht v hv o =>
      convert Search.pure (Bool × I) t ht _ hv.realify (fun i => o i.2) using 1
      funext x
      simp only [complexSuccess,success,Fintype.sum_prod_type,Fintype.sum_bool,weight,
        splitState,Bool.false_eq_true,ite_true,ite_false,← sum_add_distrib]
      refine sum_congr rfl fun _ _ => ?_
      split <;> simp
    | random I f _ ih => exact .random I f ih
  intro h
  induction h with
  | pure I t ht v hv o =>
    convert ComplexSearch.pure I t ht _ hv.complexify o using 1
    funext x
    simp [complexSuccess,success,weight,extendState]
  | random I f _ ih => exact .random I f ih

theorem decision_equiv : ComplexDecision enc n q f ↔ Decision enc n q f := by
  constructor
  · rintro ⟨I,_,u,o,hu,ho,he⟩
    refine ⟨Bool × I,inferInstance,_,fun i => o i.2,hu.realify,fun i => ho i.2,fun x => ?_⟩
    rw [he]
    simp [weight,splitState,Fintype.sum_prod_type,mul_add,sum_add_distrib]
  rintro ⟨I,_,u,o,hu,ho,he⟩
  refine ⟨I,inferInstance,_,o,hu.complexify,ho,fun x => ?_⟩
  rw [he]
  simp [weight,extendState]

end DirectProduct
