module
public import Proofs.Numerals

public import Proofs.BitModels
import Mathlib.Tactic.Linarith

/-! The two squared projection lengths give the exact output
probabilities associated to an involutory observable. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical
variable {A W : Type} [Fintype W] {q : ℕ}

attribute [local instance] ParityComposition.twoAtLeastTwo in
def component (M : UnitaryGate W) (b : Bool) (u : W → ℂ) :=
  (2:ℂ)⁻¹ • (u + (sign b:ℂ) • M.act u)

def probability (M : UnitaryGate W) (b : Bool) (u : W → ℂ) :=
  realPart (component M b u) (component M b u)

theorem projection (M : UnitaryGate W) (hm : ∀ u,M.act (M.act u) = u) (b : Bool) (u : W → ℂ) :
    M.act (component M b u) = (sign b:ℂ) • component M b u ∧
    component M b u + component M (!b) u = u ∧
    herm (component M b u) (component M (!b) u) = 0 := by
  have eigen (b : Bool) : M.act (component M b u) = (sign b:ℂ) • component M b u := by
    rw [component,map_smul,map_add,map_smul,hm]
    cases b <;>simp [add_comm,smul_add]
  refine ⟨eigen b,?_,?_⟩
  · funext i;cases b <;>simp [component] <;>ring
  have he (v w : W → ℂ) (hv : M.act v = (sign b:ℂ) • v)
      (hw : M.act w = (sign (!b):ℂ) • w) : realPart v w = 0 := by
    have e := M.preserve v w
    rw [hv,hw] at e
    cases b <;>simp [realPart,Finset.sum_add_distrib] at e ⊢ <;>linarith
  apply Complex.ext
  · exact he _ _ (eigen _) (eigen _)
  exact he _ _ (by rw [map_smul,eigen,smul_comm]) (eigen _)

theorem probability_eq (M : UnitaryGate W) (b : Bool) (u : W → ℂ) (hu : realPart u u = 1) :
    probability M b u = (1+sign b*realPart u (M.act u))/2 := by
  have split : splitState (component M b u) =
      (2:ℝ)⁻¹ • (splitState u + sign b • splitState (M.act u)) := by
    funext ⟨c,i⟩;cases c <;>simp [component,splitState]
  rw [probability,← splitState_inner,split,scale_left,scale_right,add_left,add_right,add_right,
    scale_left,scale_right,scale_left,scale_right,symm (splitState (M.act u)) (splitState u)]
  simp only [splitState_inner,hu,M.preserve,← mul_assoc,sign_mul]
  ring

theorem bit_probability [Fintype A] (f : Cube A → Bool) (ε : ℝ) (q : ℕ) :
    bitDecision f ε q ↔
      ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A (Bool × W))
        (a : Bool × W → ℂ) (M : UnitaryGate (Bool × W)),
        BitCircuit A W q U ∧ realPart a a = 1 ∧ (∀ u,M.act (M.act u) = u) ∧
        ∀ x,probability M (!(f x)) (U x a) ≤ ε := by
  have e {W : Type} [Fintype W] {U : CCircuitFn A (Bool × W)} {a : Bool × W → ℂ}
      (M : UnitaryGate (Bool × W)) (h : BitCircuit A W q U) (ha : realPart a a = 1) (x : Cube A) :
      probability M (!(f x)) (U x a) ≤ ε ↔
      1-2*ε ≤ sign (f x)*realPart (U x a) (M.act (U x a)) := by
    have hn := (Answer.standard h).realify.norm x (splitState a)
    simp only [join_split,splitState_inner,ha] at hn
    rw [probability_eq _ _ _ hn]
    cases f x <;>simp <;>constructor <;>intro <;>linarith
  constructor
  · rintro ⟨W,_,U,a,M,h,ha,hm,hf⟩
    exact ⟨W,inferInstance,U,a,M,h,ha,hm,fun x => (e M h ha x).mpr (hf x)⟩
  rintro ⟨W,_,U,a,M,h,ha,hm,hf⟩
  exact ⟨W,inferInstance,U,a,M,h,ha,hm,fun x => (e M h ha x).mp (hf x)⟩

end ParityComposition
