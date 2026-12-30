module

public import Proofs.Measurement

/-! Block extraction and the Fourier unit ball for circuits with
ordinary bit queries and arbitrary complex gates. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset Answer Coordinate
open scoped Classical
variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] {t d : ℕ}

def bitElement (p : Vec (Cube A)) (q : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A (Bool × W)) (a b : Bool × W → ℂ),
    BitCircuit A W q U ∧ realPart a a = 1 ∧ realPart b b = 1 ∧
    ∀ x,realPart b (U x a) = p x

theorem bit_unit_ball (p : Vec (Cube A)) (q : ℕ) : FourierBound p q 1 ↔ bitElement p q := by
  rw [unit_ball]
  constructor
  · intro h
    obtain ⟨W,_,U,a,b,hU,ha,hb,e⟩ := (complex_unit_ball _ _).mpr h
    obtain ⟨V,hV,z⟩ := bit_simulate hU
    refine ⟨W,inferInstance,V,embed a,embed b,hV,(inner_embed _ _).trans ha,
      (inner_embed _ _).trans hb,fun x => ?_⟩
    rw [z,inner_embed]
    exact congrArg Complex.re (e x)
  rintro ⟨W,_,U,a,b,hU,ha,hb,e⟩
  refine ⟨_,inferInstance,_,splitState a,splitState b,(standard hU).realify,
    (splitState_inner _ _).trans ha,(splitState_inner _ _).trans hb,fun x => ?_⟩
  rw [join_split,splitState_inner,e]

theorem herm_embed (u v : W → ℂ) : herm (embed u) (embed v) = herm u v := by
  rw [herm,herm,← map_smul,inner_embed,inner_embed]

theorem bextract {ψ : Vec (Cube B)} {U : CCircuitFn (A ⊕ B) (Bool × W)}
    (hU : BitCircuit (A ⊕ B) W t U) (h : dual ψ d) :
    ∃ (H : Type) (_ : Fintype H) (J K : (Bool × W → ℂ) →ₗ[ℂ] (Bool × H → ℂ))
      (V : CCircuitFn A (Bool × H)),
      (∀ u v,herm (J u) (J v) = herm u v) ∧
      (∀ u v,herm (K u) (K v) = herm u v) ∧ BitCircuit A H (t-d) V ∧
      ∀ x v w,herm (K w) (V x (J v)) = ∑ y,(ψ y:ℂ)*herm w (U (combine x y) v) := by
  obtain ⟨H,_,J,K,V,hJ,hK,hV,e⟩ := cextract (standard hU) h
  obtain ⟨Z,hZ,z⟩ := bit_simulate hV
  refine ⟨H,inferInstance,embed.comp J,embed.comp K,Z,?_,?_,hZ,fun x v w => ?_⟩
  · exact fun u v => (herm_embed _ _).trans (hJ u v)
  · exact fun u v => (herm_embed _ _).trans (hK u v)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,z,herm_embed,e]

end ParityComposition
