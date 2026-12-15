module

public import Matrices.SylvesterQR
public import Matrices.CoprimeSplitUpper
public import Matrices.ComplementarySylvester

@[expose] public section


namespace Matrices
open Matrix Module Real MeasureTheory Polynomial
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section

def lowHeightIncidence (k l : ℕ) (J : ℝ) (A : Mat (k+l))
    (W : Submodule ℚ (Fin (k+l) → ℚ)) : Prop :=
  ∃ f g : ℚ[X], f.Monic ∧ g.Monic ∧ IsCoprime f g ∧ f.natDegree = k ∧ g.natDegree = l ∧
    A.charpoly = f*g ∧ W = LinearMap.ker (aeval A.toLin' f) ∧
    rationalHeight W * rationalHeight (LinearMap.ker (aeval A.toLin' g)) ≤ J

def lowOrderValid (k l : ℕ) (H : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (J L : ℝ) (M : Matrix (Fin (k+l)) (Fin (k+l)) ℤ) : Prop :=
  let N := M.submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
  frob (H * M.map Int.cast * H⁻¹) ≤ L ∧ N.toBlocks₂₁ = 0 ∧
    lowOrderBlock J (N.toBlocks₁₁,N.toBlocks₂₂,N.toBlocks₁₂)

theorem lowOrderCountFin_card_le {k l : ℕ} {I : Type*} [Fintype I]
    (h : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (M : I → Matrix (Fin (k+l)) (Fin (k+l)) ℤ) {J L : ℝ} (hi : Function.Injective M)
    (hv : ∀ i, lowOrderValid k l h J L (M i)) :
    (Fintype.card I : ℝ≥0∞) ≤ lowOrderCountFin k l J L h := by
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  let N := fun i => (M i).submatrix e e
  have hz (i) : (N i).toBlocks₂₁ = 0 := (hv i).2.1
  let encode : I → {u : ShiftTriple k l // lowOrderBlock J u} :=
    fun i => ⟨((N i).toBlocks₁₁,(N i).toBlocks₂₂,(N i).toBlocks₁₂),(hv i).2.2⟩
  have he : Function.Injective encode := by
    intro i j hij
    have hh := congrArg Subtype.val hij
    simp only [encode,Prod.mk.injEq] at hh
    have hN : N i = N j := Matrix.ext_iff_blocks.mpr ⟨hh.1,hh.2.2,
      (hz i).trans (hz j).symm,hh.2.1⟩
    apply hi
    ext a b
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact Matrix.ext_iff.mpr hN a b
  let w := fun u : {u : ShiftTriple k l // lowOrderBlock J u} =>
    frobIndicator L (h.submatrix e e * tripleMatrix u.val * (h.submatrix e e)⁻¹)
  have hw (i) : 1 ≤ w (encode i) := by
    have hm := congrArg (fun Z => Matrix.map Z (Int.cast : ℤ → ℝ)) (fromBlocks_toBlocks (N i))
    simp only [hz i,Matrix.fromBlocks_map,Matrix.map_zero _ (Int.cast_zero (R := ℝ))] at hm
    simp only [w,encode,tripleMatrix,hm,frobIndicator]
    have hx : frob (h.submatrix e e * ((M i).map Int.cast).submatrix e e * (h.submatrix e e)⁻¹) ≤ L := by
      rw [inv_submatrix_equiv,submatrix_mul_equiv,submatrix_mul_equiv,frob_submatrix_equiv]
      exact (hv i).1
    exact le_of_eq (Set.indicator_of_mem (show _ ∈ {Y | frob Y ≤ L} from hx)
      (fun _ => (1 : ℝ≥0∞))).symm
  calc
    _ = ∑' _i : I, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑' i, w (encode i) := ENNReal.tsum_le_tsum hw
    _ ≤ ∑' p, w p := ENNReal.tsum_comp_le_tsum_of_injective he w
    _ = _ := rfl

theorem lowHeight_encoding (k l : ℕ) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ {T J : ℝ}
      {G : Matrix (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1))) ℝ},
      2 ≤ T → IsUnit G → ‖G‖ < 2 → ‖G⁻¹‖ < 2 →
      ∀ (A : Matrix (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1))) ℤ)
        (W : Submodule ℚ (Fin ((k+1)+(l+1)) → ℚ)),
        (∀ i j, |(A i j : ℝ)| ≤ T) →
        lowHeightIncidence (k+1) (l+1) J (A.map (Int.castRingHom ℚ)) W →
        ∃ γ : GL (Fin ((k+1)+(l+1))) ℤ,
          qrUpper (G * (integralGLMap _ γ).val) ∈
            twoBlockReductionDomain (k+1) (l+1) (B*log T) D ∧
          Submodule.span ℚ (Set.range fun j : Fin (k+1) => fun i => (γ i (j.castAdd (l+1)) : ℚ)) = W ∧
          lowOrderValid (k+1) (l+1) (G * (integralGLMap _ γ).val) J
            (4*(((k+1)+(l+1) : ℕ) : ℝ)^3*T) ((γ⁻¹).val * A * γ.val) := by
  obtain ⟨B,D,hB,hD,hr⟩ := adapted_qr_representative k l
    (one_le_flagHeightConstant ((k+1)+(l+1)))
  refine ⟨B,D,hB,hD,?_⟩
  rintro T J G hT hu h hi A W hA ⟨f,g,hf,hg,hc,hk,hl,he,rfl,hJ⟩
  have ht : 0 ≤ T := by linarith
  obtain ⟨_,hd,hh⟩ := coprime_flag_height ht hA hg hc he.symm
  rw [hk,hl] at hh
  obtain ⟨γ,hq,hs⟩ := hr _ (hd.trans hk) hT hh hu h hi
  obtain ⟨hz,hf',hg'⟩ := unimodular_coprime_blocks A γ hc he.symm hf hs
  refine ⟨γ,hq,hs,?_,hz,?_,?_⟩
  · have eq := integer_representative_conjugation hu.unit γ A
    exact (congrArg frob eq).le.trans (averaging_conjugate_norm G (A.map (Int.castRingHom ℝ))
      ht h hi hA)
  · unfold sylvesterCop sylvesterPair
    dsimp only
    rw [hf',hg']
    exact hc
  · let Q := (A.map (Int.castRingHom ℚ)).toLin'
    have hker (p : ℚ[X]) (x) (hx : x ∈ LinearMap.ker (aeval Q p)) :
        Q x ∈ LinearMap.ker (aeval Q p) := by
      rw [LinearMap.mem_ker] at hx ⊢
      have hh : aeval Q p * Q = Q * aeval Q p := by
        simpa only [map_mul,aeval_X] using congrArg (aeval Q) (mul_comm p X)
      rw [← Module.End.mul_apply,hh,Module.End.mul_apply,hx,map_zero]
    have ha : aeval Q (f*g) = 0 := by
      rw [← he,← Matrix.charpoly_toLin',LinearMap.aeval_self_charpoly]
    obtain ⟨d,X,hp,hh,hX⟩ := complementary_sylvester A γ (primary_kernels_isCompl hc ha)
      (hker f) (hker g) hs
    exact ⟨d,hp,hh.trans hJ,X,hX⟩

end
end Matrices
