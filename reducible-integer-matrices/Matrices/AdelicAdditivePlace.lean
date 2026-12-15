module

public import Matrices.AdelicAdditiveModulus

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical
noncomputable section

abbrev AdditivePlace (K : Type*) [Field K] [NumberField K] :=
  InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K)

variable {K : Type*} [Field K] [NumberField K]

def additiveField : AdditivePlace K → Type _ :=
  Sum.elim (fun v => v.Completion) (fun v => v.adicCompletion K)

instance additiveField_field (i : AdditivePlace K) : Field (additiveField i) := by
  cases i with
  | inl v => exact inferInstanceAs (Field v.Completion)
  | inr v => exact inferInstanceAs (Field (v.adicCompletion K))

def additiveEval (i : AdditivePlace K) : AdeleRing (𝓞 K) K →+* additiveField i := by
  cases i with
  | inl v => exact ⟨⟨⟨fun x => x.1 v,rfl⟩,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩
  | inr v => exact ⟨⟨⟨fun x => x.2 v,rfl⟩,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩

theorem additiveEval_ext {x y : AdeleRing (𝓞 K) K}
    (h : ∀ i, additiveEval i x = additiveEval i y) : x = y := by
  apply Prod.ext
  · exact funext fun v => h (.inl v)
  · ext v : 1
    exact h (.inr v)

theorem additiveEval_single (i : AdditivePlace K) (a : additiveField i) :
    ∃ x : AdeleRing (𝓞 K) K, additiveEval i x = a ∧ ∀ j, j ≠ i → additiveEval j x = 0 := by
  cases i with
  | inl v =>
    change v.Completion at a
    refine ⟨(Pi.single v a,0),?_,?_⟩
    · exact Pi.single_eq_same v a
    · rintro (w|w) h
      · exact Pi.single_eq_of_ne (show w ≠ v from fun h' => h (congrArg Sum.inl h')) a
      · rfl
  | inr v =>
    change v.adicCompletion K at a
    have hh : ∀ᶠ w : HeightOneSpectrum (𝓞 K) in cofinite,
        Pi.single v a w ∈ w.adicCompletionIntegers K := by
      filter_upwards [eventually_cofinite_ne v] with w hw
      rw [Pi.single_eq_of_ne hw]
      exact zero_mem _
    refine ⟨(0,⟨Pi.single v a,hh⟩),?_,?_⟩
    · exact Pi.single_eq_same v a
    · rintro (w|w) h
      · rfl
      · exact Pi.single_eq_of_ne (show w ≠ v from fun h' => h (congrArg Sum.inr h')) a

theorem additiveEval_unit (i : AdditivePlace K) (a : additiveField i) (ha : a ≠ 0) :
    ∃ u : (AdeleRing (𝓞 K) K)ˣ, additiveEval i u.val = a ∧ ∀ j, j ≠ i → additiveEval j u.val = 1 := by
  obtain ⟨x,hx,hx'⟩ := additiveEval_single i (a-1)
  obtain ⟨y,hy,hy'⟩ := additiveEval_single i (a⁻¹-1)
  have he : (x+1)*(y+1) = 1 := by
    apply additiveEval_ext
    intro j
    by_cases h : j=i
    · subst j; simp [hx,hy,ha]
    · simp [hx' j h,hy' j h]
  exact ⟨⟨x+1,y+1,he,by rwa [mul_comm]⟩,by simp [hx],fun j h => by simp [hx' j h]⟩

end
end Matrices
