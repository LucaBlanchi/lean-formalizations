module

public import Proofs.Measures
public import Proofs.Ratios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Interference uses just one coherent query at each time. This module
gives both conversions with the same depth, for both scheduling models. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {W A : Type} [Fintype W] {q r : ℕ} {u v : Cube A → W → ℝ} {p : Signal A}

def both {T : Type} (a b : W → T) (i : Bool × W) := if i.1 then a i.2 else b i.2

def pair (a b : W → ℝ) : Bool × W → ℝ :=
  fun i => (Real.sqrt 2)⁻¹ * both a b i

theorem pair_inner (a b c d : W → ℝ) :
    inner (pair a b) (pair c d) = (inner a c + inner b d)/2 := by
  have aux (x y : ℝ) : ((Real.sqrt 2)⁻¹*x)*((Real.sqrt 2)⁻¹*y) = x*y/2 := by
    rw [mul_mul_mul_comm,← mul_inv,Real.mul_self_sqrt (by norm_num)]
    ring
  simp only [inner,pair,aux,Fintype.sum_prod_type,Fintype.sum_bool,both,
    Bool.false_eq_true,ite_true,ite_false,← sum_div,add_div]

theorem pair_norm {a b : W → ℝ} (ha : inner a a = 1) (hb : inner b b = 1) :
    inner (pair a b) (pair a b) = 1 := by rw [pair_inner,ha,hb];norm_num

def swapGate (W : Type) [Fintype W] : Gate (Bool × W) where
  act :=
    { toFun := fun a i => a (!i.1,i.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  preserve a b := by simp [inner,Fintype.sum_prod_type,add_comm]

theorem swap_twice (v : Bool × W → ℝ) : (swapGate W).act ((swapGate W).act v) = v := by
  ext i
  simp [swapGate]

theorem swap_pair (a b : W → ℝ) :
    inner (pair a b) ((swapGate W).act (pair a b)) = inner a b := by
  have e : (swapGate W).act (pair a b) = pair b a := by
    ext i
    rcases i with ⟨k,j⟩
    cases k <;> rfl
  rw [e,pair_inner,inner_comm b a]
  ring

def sideGate (U V : Gate W) : Gate (Bool × W) where
  act :=
    { toFun := fun a => both (U.act (fun i => a (true,i))) (V.act (fun i => a (false,i)))
      map_add' := by
        intro a b
        have h (t) : (fun i => (a+b) (t,i)) = (fun i => a (t,i))+(fun i => b (t,i)) := rfl
        simp only [h,map_add]
        ext i
        cases i with | mk t j => cases t <;> rfl
      map_smul' := by
        intro c a
        have h (t) : (fun i => (c • a) (t,i)) = c • (fun i => a (t,i)) := rfl
        simp only [h,map_smul]
        ext i
        cases i with | mk t j => cases t <;> rfl }
  preserve a b := by
    have e (x y : Bool × W → ℝ) : inner x y =
        inner (fun i => x (true,i)) (fun i => y (true,i)) +
        inner (fun i => x (false,i)) (fun i => y (false,i)) := by
      simp only [inner,Fintype.sum_prod_type,Fintype.sum_bool]
    rw [e,e a b]
    exact congrArg₂ (· + ·) (U.preserve _ _) (V.preserve _ _)

theorem side_act (U V : Gate W) (a b : W → ℝ) :
    (sideGate U V).act (pair a b) = pair (U.act a) (V.act b) := by
  change both (U.act ((Real.sqrt 2)⁻¹ • a)) (V.act ((Real.sqrt 2)⁻¹ • b)) = _
  rw [map_smul,map_smul]
  ext i
  cases i with | mk t j => cases t <;> rfl

theorem Run.last (h : Run A W q u) (e : q = r+1) :
    ∃ (a : Cube A → W → ℝ) (p : W → Option A) (U : Gate W),
      Run A W r a ∧ ∀ x, u x = U.act (fun i => address x (p i)*a x i) := by
  induction h with
  | start => omega
  | free _ U ih =>
    obtain ⟨a,p,V,ha,he⟩ := ih e
    exact ⟨a,p,V.thenGate U,ha,fun x => congrArg U.act (he x)⟩
  | query h p =>
    cases Nat.succ.inj e
    exact ⟨_,p,Gate.id _,h,fun _ => rfl⟩

theorem Run.together (h : Run A W q u) (h' : Run A W q v) :
    Run A (Bool × W) q (fun x => pair (u x) (v x)) := by
  induction q generalizing u v with
  | zero =>
    have e : (fun x => pair (u x) (v x)) = fun _ => pair (u 0) (v 0) :=
      funext fun x => congrArg₂ pair (h.const rfl x 0) (h'.const rfl x 0)
    rw [e]
    exact .start _ (pair_norm (h.norm _) (h'.norm _))
  | succ q ih =>
    obtain ⟨a,p,U,ha,hu⟩ := h.last rfl
    obtain ⟨b,t,V,hb,hv⟩ := h'.last rfl
    have z := ((ih ha hb).query (both p t)).free (sideGate U V)
    convert z using 1
    funext x
    rw [hu,hv,← side_act]
    congr 1
    ext i
    rcases i with ⟨k,j⟩
    cases k <;> simp [pair,both] <;> ring

theorem Batch.together (h : Batch A W q u) (h' : Batch A W q v) :
    Batch A (Bool × W) q (fun x => pair (u x) (v x)) := by
  obtain ⟨a,p,U,ha,hu⟩ := h
  obtain ⟨b,t,V,hb,hv⟩ := h'
  refine ⟨pair a b,both p t,sideGate U V,pair_norm ha hb,?_⟩
  intro x
  dsimp only
  rw [hu,hv,← side_act]
  congr 1
  ext i
  rcases i with ⟨k,j⟩
  cases k <;> simp [pair,both] <;> ring

theorem standard_iff (A : Type) : standard A = adaptive A := by
  funext q p
  apply propext
  constructor
  · intro h
    apply Mix.map h
    rintro _ ⟨W,inst,u,M,hu,_,rfl⟩
    exact Mix.pure ⟨W,inst,u,_,hu,hu.free M,rfl⟩
  intro h
  apply Mix.map h
  rintro _ ⟨W,inst,u,v,hu,hv,rfl⟩
  exact Mix.pure ⟨Bool × W,inferInstance,_,swapGate W,hu.together hv,swap_twice,
    funext fun _ => (swap_pair _ _).symm⟩

theorem oneBatch_iff (A : Type) : oneBatch A = parallel A := by
  funext q p
  apply propext
  constructor
  · intro h
    apply Mix.map h
    rintro _ ⟨W,inst,u,M,hu,_,rfl⟩
    have hv : Batch A W q (fun x => M.act (u x)) := by
      obtain ⟨a,p,U,ha,he⟩ := hu
      exact ⟨a,p,U.thenGate M,ha,fun x => congrArg M.act (he x)⟩
    exact Mix.pure ⟨W,inst,u,_,hu,hv,rfl⟩
  intro h
  apply Mix.map h
  rintro _ ⟨W,inst,u,v,hu,hv,rfl⟩
  exact Mix.pure ⟨Bool × W,inferInstance,_,swapGate W,hu.together hv,swap_twice,
    funext fun _ => (swap_pair _ _).symm⟩

end WeakQueries
