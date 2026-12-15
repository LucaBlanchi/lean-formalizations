module

public import Matrices.AdelicAdditiveColumn
public import Matrices.AdelicProductHaar

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem localColumn_completion {R : Type*} [CommRing R] [IsLocalRing R]
    (b : Fin (n+1)) (hb : 0 ≠ b) (x : Fin (n+1) → R) (hx : ∃ i, IsUnit (x i)) :
    ∃ M : Matrix (Fin (n+1)) (Fin (n+1)) R, M.det = 1 ∧ ∀ i, M i 0 = x i := by
  suffices hh : ∃ j : Fin (n+1), 0 ≠ j ∧ ∃ c : R, IsUnit (x 0 + c * x j) by
    obtain ⟨j,hj,c,u,hu⟩ := hh
    exact ⟨additiveColumn 0 j x c u.inv,additiveColumn_det hj x c _ (by rw [← hu]; exact u.val_inv),
      additiveColumn_first hj x c u.inv⟩
  by_cases h : IsUnit (x 0)
  · exact ⟨b,hb,0,by simpa using h⟩
  obtain ⟨j,hj⟩ := hx
  refine ⟨j,fun hh => h (hh.symm ▸ hj),1,?_⟩
  rw [one_mul]
  have hw : IsUnit ((x 0 + x j) + (-x 0)) := by simpa [add_right_comm] using hj
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hw).resolve_right (by simpa using h)

def localPrimitive (x : Fin n → FiniteAdeleRing (𝓞 K) K) : Prop :=
  ∃ z : Fin n → IntegralAdeles K, (∀ i, integralFiniteMap K (z i) = x i) ∧
    ∀ v, ∃ i, IsUnit (z i v)

theorem integralColumn_completion (b : Fin (n+1)) (hb : 0 ≠ b)
    (x : Fin (n+1) → FiniteAdeleRing (𝓞 K) K) (hx : localPrimitive x) :
    ∃ g : FiniteAdelicGL K (n+1), g ∈ IntegralFiniteGL K (n+1) ∧ g.val.det = 1 ∧
      ∀ i, g.val i 0 = x i := by
  obtain ⟨z,hz,hv⟩ := hx
  choose M hM hM' using fun v => localColumn_completion b hb (fun i => z i v) (hv v)
  let A : Matrix (Fin (n+1)) (Fin (n+1)) (IntegralAdeles K) :=
    Matrix.of (fun i j v => M v i j)
  have he : A.det = 1 := by
    funext v
    let f : IntegralAdeles K →+* v.adicCompletionIntegers K :=
      ⟨⟨⟨fun x => x v,rfl⟩,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩
    exact (f.map_det A).trans (hM v)
  let u := GeneralLinearGroup.mk'' A (by rw [he];exact isUnit_one)
  let g := Units.map (integralMatrixMap K (n+1)).toMonoidHom u
  refine ⟨g,⟨⟨u.val,rfl⟩,⟨u.inv,rfl⟩⟩,?_,?_⟩
  · exact ((integralFiniteMap K).map_det A).symm.trans (by rw [he,map_one])
  · intro i
    exact (congrArg (integralFiniteMap K) (show A i 0 = z i from funext (fun v => hM' v i))).trans
      (hz i)

end
end Matrices
