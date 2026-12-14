module

public import AiMath.QuantumQuerySimplexQuadratic

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

noncomputable def simplexEffect {Ω κ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype κ] [DecidableEq κ]
    (φ : Ω→κ→ℝ) (A : Finset Ω) (p : ℝ) : Matrix κ κ ℝ :=
  let N : ℝ := Fintype.card Ω
  let c := (N-1)/N
  let d := (A.card:ℝ)*(Aᶜ.card:ℝ)/(N-1)
  c •simplexCenteredFrame φ A+p •simplexLineEffect (simplexClassSum φ A) d+
    (1/2:ℝ) •(1-c •simplexOuterSum φ Finset.univ)

 theorem simplexEffect_born {Ω κ : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype κ] [DecidableEq κ]
    (φ : Ω→κ→ℝ) (A : Finset Ω) (hA : A.Nonempty) (hB : Aᶜ.Nonempty)
    (hN : 1<(Fintype.card Ω:ℝ))
    (hg : ∀x y,φ x ⬝ᵥφ y=(if x=y then 1 else -(1/((Fintype.card Ω:ℝ)-1))))
    (p : ℝ) (y : Ω) :
    let N : ℝ := Fintype.card Ω
    let a : ℝ := A.card
    let b : ℝ := Aᶜ.card
    φ y ⬝ᵥ(simplexEffect φ A p*ᵥφ y)=
      if y∈A then 1-b/(a*(N-1))*(1-p) else a/(b*(N-1))*p := by
  intro N a b
  have ha : 0<a := by dsimp [a]; exact_mod_cast hA.card_pos
  have hb : 0<b := by dsimp [b]; exact_mod_cast hB.card_pos
  have hn : 0<N := by dsimp [N]; linarith
  have hnm : 0<N-1 := by dsimp [N]; linarith
  have hab : a+b=N := by dsimp [a,b,N]; exact_mod_cast Finset.card_add_card_compl A
  have hy : φ y ⬝ᵥφ y=1 := by simpa using hg y y
  have hw := simplex_full_frame_quadratic φ hN hg y
  simp only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] at hw
  have hcen : φ y ⬝ᵥ(simplexCenteredFrame φ A*ᵥφ y)=
      ((if y∈A then 1-(1/(N-1))^2 else 0)+a*(1/(N-1))^2)-
      a⁻¹*(simplexClassSum φ A ⬝ᵥφ y)^2 := by
    rw [simplexCenteredFrame_eq φ A hA,Matrix.sub_mulVec,dotProduct_sub,
      Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,outer_self_quadratic,
      simplexOuterSum_quadratic,simplex_gram_square_sum φ _ hg]
  have he : φ y ⬝ᵥ(simplexEffect φ A p*ᵥφ y)=
      ((N-1)/N)*(φ y ⬝ᵥ(simplexCenteredFrame φ A*ᵥφ y))+
      p*((a*b/(N-1))⁻¹*(simplexClassSum φ A ⬝ᵥφ y)^2) := by
    unfold simplexEffect simplexLineEffect
    rw [Matrix.add_mulVec,Matrix.add_mulVec,dotProduct_add,dotProduct_add]
    simp only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,Matrix.sub_mulVec,
      Matrix.one_mulVec,dotProduct_sub,outer_self_quadratic]
    rw [hy,hw]
    ring
  rw [he,hcen,simplex_class_sum_inner φ _ hg A y]
  change ((N-1)/N)*((if y∈A then 1-(1/(N-1))^2 else 0)+a*(1/(N-1))^2-
    a⁻¹*((if y∈A then 1+1/(N-1) else 0)-(1/(N-1))*a)^2)+
    p*((a*b/(N-1))⁻¹*((if y∈A then 1+1/(N-1) else 0)-(1/(N-1))*a)^2)=_
  rw [←hab]
  by_cases h : y∈A
  · simp only [h,ite_true]
    field_simp [ha.ne',hb.ne',show a+b≠0 by linarith,show a+b-1≠0 by linarith]
    <;>ring
  · simp only [h,ite_false]
    field_simp [ha.ne',hb.ne',show a+b≠0 by linarith,show a+b-1≠0 by linarith]
    <;>ring

end AiMath.Quantum
