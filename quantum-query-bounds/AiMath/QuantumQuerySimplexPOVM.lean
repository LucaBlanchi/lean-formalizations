module

public import AiMath.QuantumQuerySimplexCenteredFrame
public import AiMath.QuantumQuerySimplexClassError

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

noncomputable def simplexLineEffect {κ : Type*} (s : κ→ℝ) (d : ℝ) : Matrix κ κ ℝ :=
  d⁻¹ •Matrix.vecMulVec s s

/-- The two centered class frames and the common line exactly resolve the
full simplex frame operator. -/
theorem simplex_class_frame_decomposition {Ω κ : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype κ]
    (φ : Ω→κ→ℝ) (A : Finset Ω) (hA : A.Nonempty) (hB : Aᶜ.Nonempty)
    (hN : 1<(Fintype.card Ω:ℝ)) (hz : (∑x,φ x)=0) :
    let N : ℝ := Fintype.card Ω
    let a : ℝ := A.card
    let b : ℝ := Aᶜ.card
    let c := (N-1)/N
    let d := a*b/(N-1)
    c •simplexCenteredFrame φ A+c •simplexCenteredFrame φ Aᶜ+
        simplexLineEffect (simplexClassSum φ A) d =
      c •simplexOuterSum φ Finset.univ := by
  intro N a b c d
  have ha : 0<a := by dsimp [a]; exact_mod_cast hA.card_pos
  have hb : 0<b := by dsimp [b]; exact_mod_cast hB.card_pos
  have hn : 0<N := by dsimp [N]; linarith
  have hnm : 0<N-1 := by dsimp [N]; linarith
  have hab : a+b=N := by dsimp [a,b,N]; exact_mod_cast Finset.card_add_card_compl A
  have hout : simplexOuterSum φ A+simplexOuterSum φ Aᶜ=simplexOuterSum φ Finset.univ := by
    simpa only [simplexOuterSum] using
      Finset.sum_add_sum_compl A (fun x=>Matrix.vecMulVec (φ x) (φ x))
  have hs := simplex_class_complement_sum φ hz A
  have houter : Matrix.vecMulVec (-simplexClassSum φ A) (-simplexClassSum φ A)=
      Matrix.vecMulVec (simplexClassSum φ A) (simplexClassSum φ A) := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [simplexCenteredFrame_eq φ A hA,simplexCenteredFrame_eq φ Aᶜ hB,hs,houter]
  have hcoeff : c*a⁻¹+c*b⁻¹=d⁻¹ := by
    dsimp [c,d]
    field_simp [ha.ne',hb.ne',hn.ne',hnm.ne']
    nlinarith [hab]
  ext i j
  have ho := congrArg (fun M:Matrix κ κ ℝ=>M i j) hout
  simp only [Matrix.add_apply] at ho
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,simplexLineEffect,
    Matrix.vecMulVec_apply,smul_eq_mul]
  rw [←ho]
  have hm := congrArg (fun z : ℝ=>z*(simplexClassSum φ A i*simplexClassSum φ A j)) hcoeff
  dsimp [a,b] at hm
  nlinarith only [hm]

/-- An explicit valid binary effect for a two-class regular simplex. The
full-frame complement is shared equally outside the simplex span. -/
theorem simplex_binary_effect {Ω κ : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype κ] [DecidableEq κ]
    (φ : Ω→κ→ℝ) (A : Finset Ω) (hA : A.Nonempty) (hB : Aᶜ.Nonempty)
    (hN : 1<(Fintype.card Ω:ℝ)) (hz : (∑x,φ x)=0)
    (hW : (1-(((Fintype.card Ω:ℝ)-1)/(Fintype.card Ω:ℝ)) •
      simplexOuterSum φ Finset.univ).PosSemidef)
    (p : ℝ) (hp : 0≤p) (hp1 : p≤1) :
    let N : ℝ := Fintype.card Ω
    let c := (N-1)/N
    let d := (A.card:ℝ)*(Aᶜ.card:ℝ)/(N-1)
    let W := c •simplexOuterSum φ Finset.univ
    let L := simplexLineEffect (simplexClassSum φ A) d
    let E := c •simplexCenteredFrame φ A+p •L+(1/2:ℝ) •(1-W)
    E.PosSemidef ∧(1-E).PosSemidef := by
  intro N c d W L E
  have hn : 0<N := by dsimp [N]; linarith
  have hnm : 0<N-1 := by dsimp [N]; linarith
  have hc : 0≤c := div_nonneg hnm.le hn.le
  have hd : 0<d := by
    dsimp [d]
    exact div_pos (mul_pos (by exact_mod_cast hA.card_pos)
      (by exact_mod_cast hB.card_pos)) hnm
  have hL : L.PosSemidef := by
    have hl := (Matrix.posSemidef_vecMulVec_self_star (simplexClassSum φ A)).smul
      (inv_nonneg.mpr hd.le)
    change (d⁻¹ •Matrix.vecMulVec (simplexClassSum φ A) (simplexClassSum φ A)).PosSemidef
    simpa only [star_trivial] using hl
  have hQ := (simplexCenteredFrame_posSemidef φ A).smul hc
  have hQb := (simplexCenteredFrame_posSemidef φ Aᶜ).smul hc
  have hr : ((1/2:ℝ) •(1-W)).PosSemidef := hW.smul (by norm_num)
  refine ⟨(hQ.add (hL.smul hp)).add hr,?_⟩
  have hdecomp : c •simplexCenteredFrame φ A+c •simplexCenteredFrame φ Aᶜ+L=W :=
    simplex_class_frame_decomposition φ A hA hB hN hz
  have heq : 1-E=c •simplexCenteredFrame φ Aᶜ+(1-p) •L+(1/2:ℝ) •(1-W) := by
    ext i j
    have hh := congrArg (fun M:Matrix κ κ ℝ=>M i j) hdecomp
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hh
    change (1:Matrix κ κ ℝ) i j-
      (c*simplexCenteredFrame φ A i j+p*L i j+(1/2)*((1:Matrix κ κ ℝ) i j-W i j))=
      c*simplexCenteredFrame φ Aᶜ i j+(1-p)*L i j+(1/2)*((1:Matrix κ κ ℝ) i j-W i j)
    nlinarith only [hh]
  rw [heq]
  exact (hQb.add (hL.smul (by linarith))).add hr

#print axioms simplex_binary_effect
end AiMath.Quantum
