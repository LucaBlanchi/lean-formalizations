module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke

@[expose] public noncomputable section

namespace TwoProfiles.Characters
open Module Classical Representation
open scoped MonoidAlgebra
variable {X Y : Type} [Group X] [Group Y]

/-- A row of the ordinary character table. -/
def Row (χ : X → ℂ) :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ X V), Representation.IsIrreducible ρ ∧ χ = ρ.character

/-- A bijection on classes matching powers and carrying the set of character rows
bijectively onto the other set by pullback. -/
def PowerTables (X Y : Type) [Group X] [Group Y] :=
  ∃ f : X → Y, (∀ x y, IsConj (f x) (f y) ↔ IsConj x y) ∧
    (∀ y, ∃ x, IsConj (f x) y) ∧ (∀ x (n : ℕ), IsConj (f (x^n)) ((f x)^n)) ∧
    (∀ χ : Y → ℂ, Row χ → Row (χ ∘ f)) ∧
    (∀ ψ : X → ℂ, Row ψ → ∃ χ : Y → ℂ, Row χ ∧ ψ = χ ∘ f)

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ X V) [IsIrreducible ρ]

lemma scalar (T : Module.End ℂ V) (h : ∀ g, T * ρ g = ρ g * T) :
    ∃ c : ℂ, T = c • (1 : Module.End ℂ V) := by
  let L : IntertwiningMap ρ ρ := ⟨T,fun g => h g⟩
  obtain ⟨c,hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 L
  exact ⟨c,congrArg IntertwiningMap.toLinearMap hc.symm⟩

lemma char_ne_zero : ρ.character 1 ≠ 0 := by
  have : Nontrivial V := IsSimpleModule.nontrivial ℂ[X] ρ.asModule
  rw [char_one]
  exact_mod_cast (finrank_pos (R := ℂ) (M := V)).ne'

lemma Row.multiplication {χ : X → ℂ} (h : Row χ) {z : X} (hz : z ∈ Subgroup.center X) (x : X) :
    χ (z*x) * χ 1 = χ z * χ x := by
  obtain ⟨V,_,_,_,ρ,hi,rfl⟩ := h
  obtain ⟨c,hc⟩ := scalar ρ (ρ z) (fun g => by
    rw [← map_mul,← map_mul,(Subgroup.mem_center_iff.mp hz g)])
  simp only [character,map_mul,hc,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,map_one]
  ring

lemma Row.conj {χ : X → ℂ} (h : Row χ) {x y : X} (e : IsConj x y) : χ x = χ y := by
  obtain ⟨V,_,_,_,ρ,_,rfl⟩ := h
  obtain ⟨g,rfl⟩ := isConj_iff.mp e
  exact (ρ.char_conj x g).symm

lemma Row.one {χ : X → ℂ} (h : Row χ) : χ 1 ≠ 0 := by
  obtain ⟨V,_,_,_,ρ,_,rfl⟩ := h
  exact char_ne_zero ρ

end TwoProfiles.Characters
