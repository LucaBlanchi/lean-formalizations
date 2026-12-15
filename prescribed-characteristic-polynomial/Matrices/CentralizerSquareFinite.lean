module

public import Matrices.CentralizerBlockDensity
public import Matrices.CentralizerDivided
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Matrices.CentralizerPhysicalInvariant

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

theorem first_split_expand (U : RationalBlockSplit K a b d n m)
    (X : Rect a b (AdeleRing (𝓞 K) K)) :
    ∃ (x : Fin (a*b*finrank ℚ K) → RatAdele),
      blockLift U (X,0) =
        ∑ i, x i • rectDiag (U (ratRectCoords K a b (Pi.single i 1),0)) := by
  let L : (Fin (a*b*finrank ℚ K) → RatAdele) →+ Rect n m RatAdele :=
    { toFun := fun x => blockLift U (fullRectCoords K a b x,0)
      map_zero' := by rw [map_zero]; exact map_zero (blockLift U)
      map_add' := fun x y => by
        rw [map_add,show (fullRectCoords K a b x + fullRectCoords K a b y,(0:Fin d → RatAdele)) =
          (fullRectCoords K a b x,0) + (fullRectCoords K a b y,0) by simp,map_add] }
  have hs (c : RatAdele) (x : Fin (a*b*finrank ℚ K) → RatAdele) :
      L (c • x) = c • L x := by
    have he (y : Fin (a*b*finrank ℚ K) → RatAdele) :
        (fullSplitCoords K a b d).symm (fullRectCoords K a b y,0) =
          Sum.elim y (fun _ => 0) := by
      funext i;cases i with
      | inl i => exact congrFun ((fullRectCoords K a b).symm_apply_apply y) i
      | inr i => rfl
    have ht : (Sum.elim (c • x) (fun _ : Fin d => (0:RatAdele))) = c • Sum.elim x (fun _ => 0) := by
      funext i; cases i <;> simp
    have hr (z : splitIndex K a b d → RatAdele) :
        ratExtension (blockChange U) (c • z) = c • ratExtension (blockChange U) z :=
      Matrix.mulVec_smul ((LinearMap.toMatrix' (blockChange U).toLinearMap).map ratDiag) c z
    simp only [L,AddMonoidHom.coe_mk,ZeroHom.coe_mk,blockLift,AddEquiv.trans_apply,he,ht,hr]
    rfl
  have hd (x : Fin (a*b*finrank ℚ K) → ℚ) :
      L (ratDiag ∘ x) = rectDiag (U (ratRectCoords K a b x,0)) := by
    rw [←blockLift_diag]
    apply congrArg (blockLift U)
    apply Prod.ext
    · funext i j
      exact congrFun (fullCoords_diagonal (finProdFinEquiv.symm :
        Fin (a*b*finrank ℚ K) ≃ Fin (a*b) × FiniteIndex K) x) (finProdFinEquiv (i,j))
    funext j
    exact (map_zero ratDiag).symm
  obtain ⟨x,rfl⟩ := (fullRectCoords K a b).surjective X
  refine ⟨x,?_⟩
  have hx : ∑ i, x i • (ratDiag ∘ (Pi.single i (1:ℚ))) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [Pi.single_eq_of_ne h.symm]
    · simp
  have hh := congrArg L hx
  simp only [map_sum,hs,hd] at hh
  exact hh.symm

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

theorem first_split_commutation (U : RationalBlockSplit K a b d n m)
    {B : Matrix (Fin n) (Fin n) ℚ} {C : Matrix (Fin m) (Fin m) ℚ}
    (hu : ∀ X, Matrix.of (U (X,0)) ∈ LinearMap.ker (sylvester B C))
    (X : Rect a b (AdeleRing (𝓞 K) K)) :
    Matrix.of (blockLift U (X,0)) * C.map ratDiag =
      B.map ratDiag * Matrix.of (blockLift U (X,0)) := by
  obtain ⟨x,hx⟩ := first_split_expand U X
  have he : Matrix.of (blockLift U (X,0)) =
      ∑ i, x i • (Matrix.of (U (ratRectCoords K a b (Pi.single i 1),0))).map ratDiag := by
    rw [hx]
    apply Matrix.ext
    intro i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply]
    rfl
  rw [he,Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul,Matrix.mul_smul,←Matrix.map_mul,←Matrix.map_mul]
  have hi := hu (ratRectCoords K a b (Pi.single i 1))
  have hh : Matrix.of (U (ratRectCoords K a b (Pi.single i 1),0)) * C =
      B * Matrix.of (U (ratRectCoords K a b (Pi.single i 1),0)) := sub_eq_zero.mp hi
  rw [hh]

theorem blockLift_difference (U : RationalBlockSplit K a b d n m)
    {B : Matrix (Fin n) (Fin n) ℚ} {C : Matrix (Fin m) (Fin m) ℚ}
    (hu : ∀ z, Matrix.of (U (0,z)) ∈ LinearMap.range (sylvester B C))
    (X : Rect a b (AdeleRing (𝓞 K) K)) (z : Fin d → RatAdele) :
    ∃ W : Matrix (Fin n) (Fin m) RatAdele,
      W * C.map ratDiag - B.map ratDiag * W =
        Matrix.of (blockLift U (X,z)) - Matrix.of (blockLift U (X,0)) := by
  obtain ⟨W,hw⟩ := blockLift_comp_range U hu z
  refine ⟨W,hw.trans ?_⟩
  have he := map_sub (blockLift U) (X,z) (X,0)
  rw [show (X,z) - (X,0) = (0,z) by simp] at he
  exact congrArg Matrix.of he

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module Polynomial
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

theorem conjugate_zero_aeval {R : Type} [CommRing R] (G : GL (Fin n) R)
    {A : Matrix (Fin n) (Fin n) R} {p : R[X]} (hp : aeval A p = 0) :
    aeval (G.val * A * G.inv) p = 0 := by
  have he : G.val * A = (G.val * A * G.inv) * G.val := by rw [Matrix.mul_assoc,G.inv_val,Matrix.mul_one]
  have h := ring_intertwine_aeval he p
  apply_fun (· * G.inv) at h
  rw [hp,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_assoc,G.val_inv,Matrix.mul_one] at h
  exact h.symm

theorem blockLift_local_divided {R : Type} [CommRing R] (τ : RatAdele →+* R)
    (U : RationalBlockSplit K a b d n m)
    {B : Matrix (Fin n) (Fin n) ℚ} {C : Matrix (Fin m) (Fin m) ℚ}
    (hu : ∀ X, Matrix.of (U (X,0)) ∈ LinearMap.ker (sylvester B C))
    (hv : ∀ z, Matrix.of (U (0,z)) ∈ LinearMap.range (sylvester B C))
    (X : Rect a b (AdeleRing (𝓞 K) K)) (z : Fin d → RatAdele)
    (g : GL (Fin n) R) (h : GL (Fin m) R)
    (p : R[X]) (hB : aeval (B.map (τ.comp ratDiag)) p = 0)
    (hC : aeval (C.map (τ.comp ratDiag)) p = 0) :
    let A := g.val * B.map (τ.comp ratDiag) * g.inv
    let D := h.val * C.map (τ.comp ratDiag) * h.inv
    let Z := g.val * (Matrix.of (blockLift U (X,0))).map τ * h.inv
    let Y := g.val * (Matrix.of (blockLift U (X,z))).map τ * h.inv
    (aeval (fromBlocks A Y 0 D) p).toBlocks₁₂ = aeval A (derivative p) * Z := by
  intro A D Z Y
  obtain ⟨W,hw⟩ := blockLift_difference U hv X z
  have hc := first_split_commutation U hu X
  have hh := congrArg (fun M => M.map τ) hc
  have hd := congrArg (fun M => M.map τ) hw
  rw [Matrix.map_mul,Matrix.map_mul] at hh
  rw [Matrix.map_sub τ (map_sub τ),Matrix.map_sub τ (map_sub τ),
    Matrix.map_mul,Matrix.map_mul] at hd
  have hz : Z * D = A * Z := by
    unfold A D Z
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ h.inv h.val,h.inv_val,Matrix.mul_one,
      Matrix.mul_assoc _ g.inv g.val,g.inv_val,Matrix.mul_one,
      Matrix.mul_assoc g.val,Matrix.mul_assoc g.val (B.map (τ.comp ratDiag))]
    exact congrArg (fun x => g.val * x * h.inv) hh
  have hw' : (g.val * W.map τ * h.inv) * D - A * (g.val * W.map τ * h.inv) = Y - Z := by
    unfold A D Y Z
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ h.inv h.val,h.inv_val,Matrix.mul_one,
      Matrix.mul_assoc _ g.inv g.val,g.inv_val,Matrix.mul_one,
      Matrix.mul_assoc g.val,Matrix.mul_assoc g.val (B.map (τ.comp ratDiag))]
    have h' := congrArg (fun x => g.val * x * h.inv) hd
    simp only [Matrix.mul_sub,Matrix.sub_mul] at h'
    exact h'
  exact congrArg Matrix.toBlocks₁₂ (projected_divided_difference Y Z _ hz hw' p
    (conjugate_zero_aeval g hB) (conjugate_zero_aeval h hC))

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module Polynomial
open scoped ENNReal Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R]

theorem rational_matrix_aeval (r : ℚ →+* R) (B : Matrix ι ι ℚ) (p : ℚ[X]) :
    (aeval B p).map r = aeval (B.map r) (p.map r) :=
  map_aeval_eq_aeval_map (φ:=r) (ψ:=r.mapMatrix) (Subsingleton.elim _ _) p B

theorem rational_conjugate_det (r : ℚ →+* R) (B : Matrix ι ι ℚ) (p : ℚ[X])
    (g : GL ι R) :
    (aeval (g.val * B.map r * g.inv) (p.map r)).det = r (aeval B p).det := by
  have he : g.val * B.map r = (g.val * B.map r * g.inv) * g.val := by
    rw [Matrix.mul_assoc, g.inv_val,Matrix.mul_one]
  have hh := ring_intertwine_aeval he (p.map r)
  apply_fun (· * g.inv) at hh
  rw [Matrix.mul_assoc _ g.val g.inv,g.val_inv,Matrix.mul_one] at hh
  erw [←hh,←rational_matrix_aeval,Matrix.det_mul,Matrix.det_mul,←r.map_det,mul_right_comm,
    ←Matrix.det_mul,g.val_inv,Matrix.det_one,one_mul]

theorem derivative_det_ne_zero {f : ℚ[X]} {B : Matrix ι ι ℚ}
    (hf : f.Separable) (hb : aeval B f = 0) : (aeval B (derivative f)).det ≠ 0 := by
  obtain ⟨p,q,hpq⟩ := hf
  have he := congrArg (aeval B) hpq
  rw [map_add,map_mul,hb,mul_zero,zero_add,map_mul,map_one] at he
  intro h
  have hh := congrArg Matrix.det he
  rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at hh
  exact zero_ne_one hh

theorem integer_matrix_map_aeval {S : Type} [CommRing S] (r : S →+* R)
    (B : Matrix ι ι S) (f : ℤ[X]) :
    (aeval B f).map r = aeval (B.map r) (f.map (Int.castRingHom R)) :=
  map_aeval_eq_aeval_map (φ:=Int.castRingHom R) (ψ:=r.mapMatrix) (Subsingleton.elim _ _) f B

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module Polynomial
open scoped ENNReal Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R]

theorem subring_eval {O : Subring R} {A : Matrix ι ι R}
    (hA : ∀ i j,A i j ∈ O) (f : ℤ[X]) (i j) :
    (aeval A (f.map (Int.castRingHom R))) i j ∈ O := by
  let B : Matrix ι ι O := Matrix.of fun i j => ⟨_,hA i j⟩
  have he : B.map O.subtype = A := rfl
  have hh := integer_matrix_map_aeval O.subtype B f
  rw [he] at hh
  rw [←hh]
  exact ((aeval B f) i j).property

theorem subring_eval_deriv {O : Subring R} {A : Matrix ι ι R}
    (hA : ∀ i j,A i j ∈ O) (f : ℤ[X]) (i j) :
    (aeval A (derivative (f.map (Int.castRingHom R)))) i j ∈ O := by
  rw [derivative_map]
  exact subring_eval hA _ _ _

theorem subring_det {O : Subring R} {A : Matrix ι ι R}
    (hA : ∀ i j,A i j ∈ O) : A.det ∈ O := by
  let B : Matrix ι ι O := Matrix.of fun i j => ⟨_,hA i j⟩
  have he : B.map O.subtype = A := rfl
  erw [←he,←O.subtype.map_det]
  exact B.det.property

theorem subring_adj_mul {O : Subring R} {A Z : Matrix ι ι R}
    (hA : ∀ i j,A i j ∈ O) (hAZ : ∀ i j,(A * Z) i j ∈ O) :
    ∀ i j,(A.det • Z) i j ∈ O := by
  let B : Matrix ι ι O := Matrix.of fun i j => ⟨_,hA i j⟩
  let W : Matrix ι ι O := Matrix.of fun i j => ⟨_,hAZ i j⟩
  have he : (B.adjugate * W).map O.subtype = A.det • Z := by
    rw [Matrix.map_mul,show B.adjugate.map O.subtype = A.adjugate from O.subtype.map_adjugate B]
    change A.adjugate * (A * Z) = _
    rw [←Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  rw [←he]
  exact fun i j => ((B.adjugate * W) i j).property

theorem subring_block_eval {O : Subring R} {A Z D : Matrix ι ι R}
    (hA : ∀ i j,A i j ∈ O) (hZ : ∀ i j,Z i j ∈ O) (hD : ∀ i j,D i j ∈ O)
    (f : ℤ[X]) (i j) :
    (aeval (fromBlocks A Z 0 D) (f.map (Int.castRingHom R))).toBlocks₁₂ i j ∈ O := by
  refine subring_eval (A:=fromBlocks A Z 0 D) ?_ f (Sum.inl i) (Sum.inr j)
  rintro (i|i) (j|j)
  · exact hA i j
  · exact hZ i j
  · exact O.zero_mem
  · exact hD i j

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module Polynomial
open scoped ENNReal Classical
noncomputable section

/-- Rational data for consecutive equal layers, in the same integral basis. -/
structure SquareData (K : Type) [Field K] [NumberField K] (a n d : ℕ) where
  e : Fin n ≃ Fin a × FiniteIndex K
  B : Matrix (Fin n) (Fin n) ℚ
  p : ℤ[X]
  sep : (p.map (Int.castRingHom ℚ)).Separable
  ann : aeval B (p.map (Int.castRingHom ℚ)) = 0
  U : RationalBlockSplit K a a d n n
  first : ∀ X : Rect a a K, U (X,0) = restrictEntries (rationalCoords e) (rationalCoords e) X
  ker : ∀ X, Matrix.of (U (X,0)) ∈ LinearMap.ker (sylvester B B)
  ran : ∀ z, Matrix.of (U (0,z)) ∈ LinearMap.range (sylvester B B)

variable {K : Type} [Field K] [NumberField K] {a n d : ℕ}

theorem squareData_exists (e : Fin n ≃ Fin a × FiniteIndex K)
    (B : Matrix (Fin n) (Fin n) ℚ) (p : ℤ[X])
    (hs : (p.map (Int.castRingHom ℚ)).Separable)
    (hB : aeval B (p.map (Int.castRingHom ℚ)) = 0)
    (t : PowerBasis ℚ K)
    (hu : ∀ x,rationalCoords e (B *ᵥ x) = t.gen • rationalCoords e x) :
    ∃ D : SquareData K a n (splitDim B B), D.e = e ∧ D.B = B ∧ D.p = p := by
  obtain ⟨U,hU⟩ := exists_interSplit (rationalCoords e) (rationalCoords e) hs hB hB t hu hu
  have he (X : Rect a a K) : U (X,0) =
      restrictEntries (rationalCoords e) (rationalCoords e) X := by
    have hh := hU (X,0)
    rw [map_zero,Submodule.coe_zero,add_zero] at hh
    exact hh
  refine ⟨⟨e,B,p,hs,hB,U,he,?_,?_⟩,rfl,rfl,rfl⟩
  · intro X
    rw [he,←restrictEntries_range (rationalCoords e) (rationalCoords e) t hu hu]
    exact ⟨X,rfl⟩
  · intro z
    have hh := hU (0,z)
    erw [map_zero (restrictEntries (rationalCoords e) (rationalCoords e)),zero_add] at hh
    rw [hh]
    exact (rangeCoordinates B B z).property

namespace SquareData
variable (D : SquareData K a n d)

def delta : ℚ := (aeval D.B (derivative (D.p.map (Int.castRingHom ℚ)))).det

theorem delta_ne : D.delta ≠ 0 := derivative_det_ne_zero D.sep D.ann

theorem ann_map {R : Type} [CommRing R] (r : ℚ →+* R) :
    aeval (D.B.map r) (D.p.map (Int.castRingHom R)) = 0 := by
  have he := rational_matrix_aeval r D.B (D.p.map (Int.castRingHom ℚ))
  rw [D.ann,Matrix.map_zero _ (map_zero r),Polynomial.map_map,
    show r.comp (Int.castRingHom ℚ) = Int.castRingHom R from Subsingleton.elim _ _] at he
  exact he.symm

theorem delta_map {R : Type} [CommRing R] (r : ℚ →+* R) (g : GL (Fin n) R) :
    (aeval (g.val * D.B.map r * g.inv) (derivative (D.p.map (Int.castRingHom R)))).det =
      r D.delta := by
  have h := rational_conjugate_det r D.B (derivative (D.p.map (Int.castRingHom ℚ))) g
  rw [← derivative_map,Polynomial.map_map,
    show r.comp (Int.castRingHom ℚ) = Int.castRingHom R from Subsingleton.elim _ _] at h
  exact h

end SquareData
end
end Matrices.Prescribed

namespace Matrices.Prescribed.SquareData
open NumberField MeasureTheory Matrix Module Polynomial
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a n d : ℕ} (D : SquareData K a n d)
    {g h : LayerGroup n} {T : ℝ} 

theorem delta_int (hg : LayerTest D.B T g) : ∃ t : ℤ, (t:ℚ) = D.delta := by
  have he := subring_det (subring_eval_deriv ((finiteIntegral_entries _).mp hg.2) D.p)
  rw [D.delta_map] at he
  obtain ⟨z,hz⟩ := (additive_finite_integral_iff (𝓞 ℚ) ℚ _).mp he
  exact ⟨_,(Rat.ringOfIntegersEquiv_apply_coe z).trans hz⟩

theorem finite_lift_component (x : AdelicGL K a) :
    (Matrix.of (blockLift D.U (x.val,0))).map (RingHom.snd ℝ (FinRing ℚ)) =
      (finiteCoords D.e).matrix (adelicGLProduct K a x).2.val := by
  have h := blockLift_mask D.U (x.val,(0:Fin d → RatAdele))
  have hz : maskRat ∘ (0 : Fin d → RatAdele) = 0 := rfl
  unfold maskSplit at h
  rw [hz] at h
  have hh := blockLift_finite_intertwiner D.e D.U D.first (adelicGLProduct K a x).2.val
  exact Matrix.ext fun i j => congrArg (fun M => (M i j).2) (h.symm.trans hh)

theorem finite_derivative (hg : LayerTest D.B T g) (hh : LayerTest D.B T h)
    (x : AdelicGL K a) (z : Fin d → RatAdele)
    (hY : blockLift D.U (x.val,z) ∈ physicalRegion g h T) :
    (algebraMap ℚ (FinRing ℚ) D.delta) •
      (g.2.val * (finiteCoords D.e).matrix (adelicGLProduct K a x).2.val * h.2.inv) ∈
        (integralMatrixMap ℚ n).range := by
  let r := algebraMap ℚ (FinRing ℚ)
  let A := g.2.val * D.B.map r * g.2.inv
  let H := h.2.val * D.B.map r * h.2.inv
  let Y := physicalFinite g h (blockLift D.U (x.val,z))
  let Z := g.2.val * (finiteCoords D.e).matrix (adelicGLProduct K a x).2.val * h.2.inv
  have ha : ∀ i j,A i j ∈ finInt ℚ := (finiteIntegral_entries _).mp hg.2
  have hb : ∀ i j,H i j ∈ finInt ℚ := (finiteIntegral_entries _).mp hh.2
  have hy : ∀ i j,Y i j ∈ finInt ℚ := hY.2
  have he := blockLift_local_divided (RingHom.snd ℝ (FinRing ℚ)) D.U D.ker D.ran x.val z
    g.2 h.2 (D.p.map (Int.castRingHom (FinRing ℚ))) (D.ann_map _) (D.ann_map _)
  dsimp only at he
  rw [D.finite_lift_component] at he
  have hp := subring_block_eval ha hy hb D.p
  have hh' : ∀ i j, (aeval A (derivative (D.p.map (Int.castRingHom (FinRing ℚ)))) * Z) i j ∈
      finInt ℚ := by
    rw [←show (aeval (fromBlocks A Y 0 H) (D.p.map (Int.castRingHom (FinRing ℚ)))).toBlocks₁₂ =
      aeval A (derivative (D.p.map (Int.castRingHom (FinRing ℚ)))) * Z from he]
    exact hp
  rw [finiteIntegral_entries,←D.delta_map r g.2]
  exact subring_adj_mul (subring_eval_deriv ha D.p) hh'

end
end Matrices.Prescribed.SquareData
