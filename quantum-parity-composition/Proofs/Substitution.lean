module

public import Proofs.ComplexExtraction
public import Proofs.Quantitative
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Block substitution. A clean inner computation is applied under the
control of the outer query address, including an idle sector. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical
variable {A B W H : Type} [Fintype W] [Fintype H] [Fintype A] [Fintype B] {q d : ℕ}

def blockCompose (f : Cube A → Bool) (g : Cube B → Bool) (x : Cube (A × B)) :=
  f (fun i => g (fun j => x (i,j)))

namespace Substitution

def atBlock (P : Oracle B W) (i : A) : Oracle (A × B) W where
  part j := if j.1 = i then P.part j.2 else 0
  adj j u v := by split <;>simp [P.adj]
  idem j v := by split <;>simp [P.idem]
  disjoint := by
    rintro ⟨j,u⟩ ⟨l,v⟩ h a
    by_cases e : j = i <;>by_cases y : l = i <;>simp [e,y]
    exact P.disjoint u v (fun z => h (Prod.ext (e.trans y.symm) z)) a

theorem on_block {U : CircuitFn B W} (h : Circuit B W d U) (i : A) :
    Circuit (A × B) W d (fun x => U (fun j => x (i,j))) := by
  induction h with
  | start => exact .start
  | free _ G ih => exact ih.free G
  | query _ P ih =>
    convert ih.query (atBlock P i) using 1
    ext x v j
    simp [Oracle.step,Fintype.sum_prod_type,atBlock,Finset.sum_apply]
    rw [sum_eq_single i (s:=univ) (f:=fun a => ∑ j,(sign (x (a,j))-1)*_)]
    · simp
    · intro a _ ha;simp [ha]
    simp

theorem clean {g : Cube B → Bool} (h : phase g d) :
    ∃ (H : Type) (_ : Fintype H) (a : Vec H),inner a a = 1 ∧ Clean H a d g := by
  obtain ⟨H,_,U,a,b,hU,ha,hb,h⟩ := h
  obtain ⟨G,hG⟩ := Moment.align (fun _ : Unit => b) (fun _ => a)
    (by funext i j;simp [Moment.gram,ha,hb])
  exact ⟨_,inferInstance,a,ha,_,hU.free G,fun x => by rw [h,map_smul,hG ()]⟩

def outputs (g : Cube B → Bool) (x : Cube (A × B)) (i : A) := g (fun j => x (i,j))

theorem conditional_phase {g : Cube B → Bool} {a : Vec H} (hg : Clean H a d g)
    (p : W → Option A) :
    ∃ U,Circuit (A × B) (W × H) d U ∧ ∀ x v,
      U x (tensor v a) = tensor (fun i => letter (outputs g x) (p i)*v i) a := by
  obtain ⟨V,hV,e⟩ := hg
  have one (i : Option A) : ∃ U,Circuit (A × B) H d U ∧ ∀ x,
      U x a = letter (outputs g x) i • a := by
    cases i with
    | none => exact ⟨_,Circuit.start.pad (Nat.zero_le _),fun _ => (one_smul ℝ a).symm⟩
    | some i => exact ⟨_,on_block hV i,fun x => e _⟩
  choose U hU h using one
  refine ⟨_,bundled (fun i => U (p i)) (fun i => hU _),fun x v => ?_⟩
  funext ⟨i,j⟩
  obtain ⟨G,hG⟩ := (hU (p i)).gate x
  change U (p i) x (v i • a) j = letter (outputs g x) (p i)*v i*a j
  rw [hG,map_smul,← hG,h]
  simp [mul_left_comm,mul_assoc]

theorem simulate {g : Cube B → Bool} {a : Vec H} (hg : Clean H a d g)
    {U : CCircuitFn A W} (h : CCircuit A W q U) :
    ∃ V,Circuit (A × B) ((Bool × W) × H) (q*d) V ∧ ∀ x v,
      V x (tensor (splitState v) a) = tensor (splitState (U (outputs g x) v)) a := by
  induction h with
  | start => rw [zero_mul];exact ⟨_,.start,fun _ _ => rfl⟩
  | free _ G ih =>
    obtain ⟨V,hV,e⟩ := ih
    obtain ⟨Z,hZ,z⟩ := ((Circuit.start (A:=A × B)).free G.realify).columns H
    exact ⟨_,hV.append hZ,fun x v => by rw [e,z];rfl⟩
  | query _ p ih =>
    obtain ⟨V,hV,e⟩ := ih
    obtain ⟨Z,hZ,z⟩ := conditional_phase hg (fun i : Bool × W => p i.2)
    rw [Nat.succ_mul]
    exact ⟨_,hV.append hZ,fun x v => by rw [e,z,split_mul]⟩

theorem upper (f : Cube A → Bool) (g : Cube B → Bool) :
    L₀ (blockCompose f g) ≤ L₀ f * L₀ g := by
  obtain ⟨H,_,a,ha,h⟩ := clean (exact_L g)
  obtain ⟨W,_,U,b,c,hU,hb,hc,e⟩ := (complex_clean _ _).mpr (exact_L f)
  obtain ⟨V,hV,z⟩ := simulate h hU
  refine Nat.sInf_le (s:={n | phase (blockCompose f g) n})
    ⟨_,inferInstance,V,tensor (splitState b) a,tensor (splitState c) a,hV,?_,?_,fun x => ?_⟩
  · rw [tensor_inner,ha,splitState_inner,hb,mul_one]
  · rw [tensor_inner,ha,splitState_inner,hc,mul_one]
  rw [z,e]
  have h₁ : splitState ((sign (f (outputs g x)):ℂ) • c) =
      fun i => sign (f (outputs g x)) * splitState c i :=
    split_mul (fun _ => sign (f (outputs g x))) c
  rw [h₁]
  funext i
  exact mul_assoc _ _ _

end Substitution
end ParityComposition
