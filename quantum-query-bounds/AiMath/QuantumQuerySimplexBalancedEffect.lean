module

public import AiMath.QuantumQuerySimplexEffectError

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

/-- The balanced simplex effect is a valid POVM and gives the same error
on both classes. This constructs the effect, rather than assuming a
classification theorem about simplex measurements. -/
theorem simplex_balanced_effect {Ω κ : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype κ] [DecidableEq κ]
    (φ : Ω→κ→ℝ) (A : Finset Ω) (hA : A.Nonempty) (hB : Aᶜ.Nonempty)
    (hN : 1<(Fintype.card Ω:ℝ))
    (hg : ∀x y,φ x ⬝ᵥφ y=(if x=y then 1 else -(1/((Fintype.card Ω:ℝ)-1))))
    (hW : (1-(((Fintype.card Ω:ℝ)-1)/(Fintype.card Ω:ℝ)) •
      simplexOuterSum φ Finset.univ).PosSemidef) :
    ∃E : Matrix κ κ ℝ, E.PosSemidef ∧(1-E).PosSemidef ∧
      ∀y,φ y ⬝ᵥ(E*ᵥφ y)=
        if y∈A then 1-((A.card:ℝ)*(Aᶜ.card:ℝ)/
          (((Fintype.card Ω:ℝ)-1)*((A.card:ℝ)^2+(Aᶜ.card:ℝ)^2)))
        else (A.card:ℝ)*(Aᶜ.card:ℝ)/
          (((Fintype.card Ω:ℝ)-1)*((A.card:ℝ)^2+(Aᶜ.card:ℝ)^2)) := by
  let a : ℝ := A.card
  let b : ℝ := Aᶜ.card
  let d : ℝ := (Fintype.card Ω:ℝ)-1
  have ha : 0<a := by dsimp [a]; exact_mod_cast hA.card_pos
  have hb : 0<b := by dsimp [b]; exact_mod_cast hB.card_pos
  have hd : 0<d := by dsimp [d]; linarith
  let p := (b/(a*d))/(b/(a*d)+a/(b*d))
  have hs := simplex_common_line_error a b d ha hb hd
  change 0≤p ∧p≤1 ∧ b/(a*d)*(1-p)=a*b/(d*(a^2+b^2)) ∧
    a/(b*d)*p=a*b/(d*(a^2+b^2)) at hs
  have hz := regular_simplex_sum_zero φ hN hg
  let E := simplexEffect φ A p
  have hvalid : E.PosSemidef ∧(1-E).PosSemidef :=
    simplex_binary_effect φ A hA hB hN hz hW p hs.1 hs.2.1
  refine ⟨E,hvalid.1,hvalid.2,fun y=>?_⟩
  have he := simplexEffect_born φ A hA hB hN hg p y
  change φ y ⬝ᵥ(E*ᵥφ y)=(if y∈A then 1-b/(a*d)*(1-p) else a/(b*d)*p) at he
  rw [he,hs.2.2.1,hs.2.2.2]

#print axioms simplex_balanced_effect
end AiMath.Quantum
