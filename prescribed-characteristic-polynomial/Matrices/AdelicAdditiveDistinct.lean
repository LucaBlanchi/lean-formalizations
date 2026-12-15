module

public import Matrices.AdelicAdditiveAdjacent
public import Matrices.AdelicAdditiveStandardOffset

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix MeasureTheory
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] {n a : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin a) (Fin a) K)

def negativeSylvester {R : Type*} [CommRing R] (φ : K →+* R) :
    Matrix (Fin n) (Fin a) R →+ Matrix (Fin n) (Fin a) R where
  toFun x := B.map φ * x - x * C.map φ
  map_zero' := by simp
  map_add' x y := by rw [Matrix.add_mul,Matrix.mul_add];abel

theorem negativeSylvester_surjective {R : Type*} [CommRing R] (φ : K →+* R)
    (h : Function.Surjective (sylvester B C)) :
    Function.Surjective (negativeSylvester B C φ) := by
  let I := Fin n × Fin a
  let e (i : I) := Matrix.single i.1 i.2 (1:K)
  choose P hP using fun i : I => h (-e i)
  intro X
  let t (i : I) := X i.1 i.2
  refine ⟨∑ i, t i • (P i).map φ,?_⟩
  have he : (∑ i, t i • (e i).map φ) = X := by
    ext j k
    simp [Matrix.sum_apply,e,Matrix.single_apply,t, I, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro l _ hl; simp [hl]
  conv_rhs => rw [← he]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hx : B * P i - P i * C = e i := by
    rw [← neg_sub,show P i * C - B * P i = -e i from hP i,neg_neg]
  change B.map φ * (t i • (P i).map φ) - (t i • (P i).map φ) * C.map φ = _
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,← Matrix.map_mul,← Matrix.map_mul,
    ← Matrix.map_sub φ (map_sub φ),hx]

variable [NumberField K]
local notation "φ" => algebraMap K (AdeleRing (𝓞 K) K)

def distinctDiagonal (n a : ℕ) : Matrix (Fin n) (Fin a) K →+ RectAdelic K n a where
  toFun x := x.map φ
  map_zero' := Matrix.map_zero _ (map_zero _)
  map_add' := Matrix.map_add _ (map_add _)

theorem distinctDiagonal_exact (n a : ℕ) :
    ExactCell (distinctDiagonal (K:=K) n a).range (adelicRectCell K n a) := by
  let Γ := additiveCopies (Fin n)
    (additiveCopies (Fin a) (AdeleRing.principalSubgroup (𝓞 K) K))
  have he : (distinctDiagonal (K:=K) n a).range = Γ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact fun i j => ⟨y i j,rfl⟩
    · intro hx
      choose y hy using hx
      exact ⟨Matrix.of y,by apply Matrix.ext;intro i j;exact hy i j⟩
  rw [he]
  exact exactCell_product (Fin n)
    (exactCell_product (Fin a) (additive_adele_exact (𝓞 K) K))

def affineDiagEquiv (Z : Matrix (Fin n) (Fin a) K) (h : Function.Surjective (sylvester B C)) :
    LinearMap.range (sylvester B C) ≃ (distinctDiagonal (K:=K) n a).range :=
  Equiv.ofBijective (fun W => ⟨_,Z+W.val,rfl⟩) (by
    constructor
    · intro x y he
      apply Subtype.ext
      apply add_left_cancel (a := Z)
      ext i j
      exact diagonalAdele_injective K (congrArg (fun z => z.val i j) he)
    · rintro ⟨_,Y,rfl⟩
      refine ⟨⟨Y-Z,h (Y-Z)⟩,Subtype.ext ?_⟩
      change distinctDiagonal n a (Z+(Y-Z)) = distinctDiagonal n a Y
      rw [show Z+(Y-Z)=Y by abel])

theorem adjacentMean_distinct (h : Function.Surjective (sylvester B C))
    (Z : Matrix (Fin n) (Fin a) K) (f : RectAdelic K n a → ℝ≥0∞) (hf : Measurable f) :
    adjacentMean B C Z f = ∫⁻ y, f y ∂rectHaar K n a := by
  let _ : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have hcM : Countable (Matrix (Fin n) (Fin a) K) := inferInstanceAs (Countable (Fin n → Fin a → K))
  have hc : Countable (distinctDiagonal (K:=K) n a).range :=
    Set.countable_range (distinctDiagonal n a)
  have hc' : Countable (LinearMap.range (sylvester B C)) := Subtype.val_injective.countable
  have ha : MeasurableAdd₂ (RectAdelic K n a) :=
    inferInstanceAs (MeasurableAdd₂ (Fin n → Fin a → AdeleRing (𝓞 K) K))
  have hr : Measurable (negativeSylvester B C φ) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [negativeSylvester,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Matrix.sub_apply,Matrix.mul_apply]
    exact (Finset.measurable_sum _ fun _ _ => measurable_const.mul Matrix.measurable_apply).sub
      (Finset.measurable_sum _ fun _ _ => Matrix.measurable_apply.mul measurable_const)
  have H := distinctDiagonal_exact (K:=K) n a
  have hm := adelicRectCell_measurable K n a
  have hu := adelicRectCell_volume K n a
  refine Eq.trans ?_ (H.torus_periodization hm hu H hm hu _ hr (negativeSylvester_surjective B C φ h) ?_ hf)
  · let G (W : LinearMap.range (sylvester B C)) (x : RectAdelic K n a) :=
      f ((Z + W.val).map φ - x * C.map φ + B.map φ * x)
    have hg (W) : G W = fun x => f ((affineDiagEquiv B C Z h W).val + negativeSylvester B C φ x) := by
      funext x
      apply congrArg f
      change _ = (Z + W.val).map φ + (B.map φ * x - x * C.map φ)
      abel
    unfold adjacentMean
    rw [← lintegral_tsum (f := G) (fun W => by rw [hg]; exact (hf.comp (measurable_const.add hr)).aemeasurable)]
    apply lintegral_congr
    intro x
    exact (tsum_congr (fun W => congrFun (hg W) x)).trans
      ((affineDiagEquiv B C Z h).tsum_eq (fun z => f (z.val + negativeSylvester B C φ x)))
  · rintro _ ⟨X,rfl⟩
    refine ⟨B*X - X*C,?_⟩
    change (B*X - X*C).map φ = B.map φ * X.map φ - X.map φ * C.map φ
    rw [Matrix.map_sub φ (map_sub φ),Matrix.map_mul,Matrix.map_mul]

end
end Matrices.Prescribed
