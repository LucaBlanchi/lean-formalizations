module

public import Proofs.MomentReadout
import Mathlib.Tactic.Linarith

/-! The Fourier completely bounded unit ball equals the set of real circuit elements. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical
variable {A : Type} [Fintype A] {t : ℕ}

def element (p : Vec (Cube A)) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CircuitFn A W) (a b : Vec W),
    Circuit A W t U ∧ inner a a = 1 ∧ inner b b = 1 ∧ ∀ x,inner b (U x a) = p x

open Probe Moment

theorem unit_ball (p : Vec (Cube A)) (t : ℕ) : FourierBound p t 1 ↔ element p t := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := certificate h
    obtain ⟨U,hU,hu⟩ := build hw (Fin.last t)
    refine ⟨_,inferInstance,U,basis none,basis none,hU,basis_norm _,basis_norm _,fun x => ?_⟩
    rw [hu,basis_left,prior,Fin.lastCases_last]
    rfl
  rintro ⟨W,_,U,a,b,hU,ha,hb,hf⟩
  apply (duality _ _).mpr
  intro H _ u v D μ hc huv _ ht
  obtain ⟨y,hy,he⟩ := test_state hU a ha u v D μ hc ht
  have eq := congrArg (inner b) (he [] (by simp))
  simp only [observe,run,List.foldr_nil,LinearMap.id_apply,basis_right,sum_right,
    word,List.map_nil,List.prod_nil,mul_one,scale_right,hf] at eq
  have m := output_le u y b hb
  simp only [sum_right,scale_right] at m
  rw [eq,huv] at m
  exact m.trans (by linarith)

end ParityComposition
