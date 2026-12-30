module

public import Proofs.MomentShift
public import Proofs.MomentAlign
import Mathlib.Tactic.Linarith

/-! Reconstruction of normalized circuit states from a Gram certificate. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Moment
open Finset
open scoped Classical
variable {A X W : Type} [Fintype W] [Fintype A] {t : ℕ}

def address (f : W → Option A) : Oracle A W where
  part := fun i =>
    { toFun := fun v w => if f w = some i then v w else 0
      map_add' := by intros;ext;simp;split <;>simp
      map_smul' := by intros;ext;simp }
  adj i u v := by
    refine sum_congr rfl fun w _ => ?_
    simp
  idem i u := by ext;simp;tauto
  disjoint i j h u := by ext w;by_cases e : f w = some i <;> simp [e,h]

theorem address_step (f : W → Option A) (x : Cube A) (v : Vec W) (w : W) :
    (address f).step x v w = letter x (f w)*v w := by
  cases h : f w with
  | none => simp [Oracle.step,address,Finset.sum_apply,h,letter]
  | some i => simp [Oracle.step,address,Finset.sum_apply,h,letter];ring

abbrev Room (A : Type) := Option (Option A × Cube A)
abbrev Data (A : Type) (t : ℕ) := Witness (Cube A) (Stage A t)

def port : Room A → Option A
  | none => none
  | some (i,_) => i

def before (w : Data A t) (j : Fin t) (x : Cube A) : Vec (Room A) :=
  pad (fun k => w (some (j,k.1)) x k.2) 0

def output (w : Data A t) (p : Vec (Cube A)) (x : Cube A) : Vec (Room A) :=
  pad (fun k => if k.1 = none then w none x k.2 else 0) (p x)

def prior (w : Data A t) (p : Vec (Cube A)) (j : Fin (t+1)) : Cube A → Vec (Room A) :=
  Fin.lastCases (output w p) (before w) j

def post (w : Data A t) (j : Fin t) (x : Cube A) :=
  (address port).step x (before w j x)

theorem gram_before (w : Data A t) (j : Fin t) :
    gram (before w j) = ∑ i,gram (w (some (j,i))) := by
  ext x y
  simp [gram,before,inner,Fintype.sum_option,Fintype.sum_prod_type,pad,Finset.sum_apply]

theorem gram_post (w : Data A t) (j : Fin t) :
    gram (post w j) = ∑ i,conjugate i (gram (w (some (j,i)))) := by
  ext x y
  simp only [gram,post,inner,Fintype.sum_option,address_step,port,before,pad,letter,
    mul_zero,one_mul,zero_add,Fintype.sum_prod_type,Finset.sum_apply,conjugate,
    LinearMap.coe_mk,AddHom.coe_mk,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gram_output (w : Data A t) (p : Vec (Cube A)) :
    gram (output w p) = gram (w none) + ray p := by
  ext x y
  simp [gram,output,inner,Fintype.sum_option,Fintype.sum_prod_type,pad,ray,add_comm]

theorem slot_sum (u : Record X t) : (∑ j,slot j (u j)) = u := by
  ext k x y
  simp [slot,Finset.sum_apply,ite_apply]

theorem recursion {w : Data A t} {p : Vec (Cube A)} (hw : report tick w = wanted t p) :
    gram (prior w p 0) = ray 1 ∧ ∀ j : Fin t,gram (prior w p j.succ) = gram (post w j) := by
  let V : Record (Cube A) t := fun j => gram (prior w p j)
  let U : Record (Cube A) t := Fin.cases (ray 1) (fun j => gram (post w j))
  have e : V = U := by
    rw [←slot_sum V,←slot_sum U,Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun j => slot j (U j))]
    simp only [V,U,prior,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.cases_zero,
      Fin.cases_succ,gram_before,gram_post,gram_output,map_add,map_sum,Fintype.sum_option]
    simp only [report,wanted,Fintype.sum_option,Fintype.sum_prod_type,tick,
      LinearMap.sub_apply,LinearMap.comp_apply,sum_sub_distrib] at hw
    linear_combination (norm := abel) hw
  refine ⟨congrFun e 0,fun j => ?_⟩
  exact (congrFun e j.succ).trans (Fin.cases_succ _)

theorem build {w : Data A t} {p : Vec (Cube A)} (hw : report tick w = wanted t p)
    (j : Fin (t+1)) : ∃ U,Circuit A (Room A) j.val U ∧ ∀ x,U x (basis none) = prior w p j x := by
  induction j using Fin.induction with
  | zero =>
    have e : gram (fun _ : Cube A => basis (none : Room A)) = gram (prior w p 0) := by
      rw [(recursion hw).1]
      ext;simp [gram,ray,basis]
    obtain ⟨G,hG⟩ := align _ _ e
    exact ⟨_,Circuit.start.free G,hG⟩
  | succ j ih =>
    obtain ⟨U,hU,hu⟩ := ih
    obtain ⟨G,hG⟩ := align _ _ ((recursion hw).2 j).symm
    refine ⟨_,(hU.query (address port)).free G,fun x => ?_⟩
    rw [hu,prior,Fin.lastCases_castSucc]
    exact hG x

end ParityComposition.Moment
