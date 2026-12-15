module

public import Matrices.AdelicAdditiveSupported
public import Matrices.AdelicAdditiveDiagonal

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def additiveTail (n : ℕ) (i : AdditivePlace K) :
    Subgroup (GL (Fin n) (additiveField i)) := by
  cases i with
  | inl v => exact ⊥
  | inr v => exact ((v.adicCompletionIntegers K).toSubring.matrix (n:=Fin n)).toSubmonoid.units

theorem additiveTail_bad (g : AdelicGL K n) :
    {i | additiveGLAt n i g ∉ additiveTail n i}.Finite := by
  have hh (A : MatrixAdeles K n) : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ i j, (A i j).2 v ∈ v.adicCompletionIntegers K :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (A i j).2.property
  have h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      additiveGLAt n (.inr v) g ∈ additiveTail n (.inr v) :=
    ((hh g.val).and (hh g.inv)).mono fun _ hv => ⟨hv.1,hv.2⟩
  apply ((Set.finite_range (Sum.inl : InfinitePlace K → AdditivePlace K)).union
    ((eventually_cofinite.mp h).image Sum.inr)).subset
  rintro (v|v) hv
  · exact Or.inl ⟨v,rfl⟩
  · exact Or.inr ⟨v,hv,rfl⟩

theorem additiveTail_entry (g : AdelicGL K n) (h : ∀ i, additiveGLAt n i g ∈ additiveTail n i) :
    g.val.map (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) = 1 ∧ ∀ i j, (g.val i j).2 ∈ (additiveIntegralMap (𝓞 K) K).range := by
  constructor
  · ext i j : 1
    funext v
    have hh : additiveGLAt n (.inl v) g = 1 := h (.inl v)
    have ht := congrArg (fun M => (M : GL (Fin n) (additiveField (.inl v))).val i j) hh
    change (g.val i j).1 v = (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) i j v
    change (g.val i j).1 v = (1 : Matrix (Fin n) (Fin n) (additiveField (.inl v))) i j at ht
    by_cases hij : i = j <;> simp only [Matrix.one_apply,hij,ite_true,ite_false] at ht ⊢ <;> exact ht
  · intro i j
    apply additive_finite_membership.mpr
    intro v
    exact (h (.inr v)).1 i j

theorem additiveTail_preserve (g : AdelicGL K n) (h : ∀ i, additiveGLAt n i g ∈ additiveTail n i)
    {x : AdelicVector K n} (hx : x ∈ adelicVectorCell K n) :
    adelicVectorAction g x ∈ adelicVectorCell K n := by
  obtain ⟨ha,hf⟩ := additiveTail_entry g h
  intro i _
  constructor
  · have hh : (g.val.mulVec x i).1 = (x i).1 := by
      let f := RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
      calc
        _ = (g.val.map f *ᵥ (f ∘ x)) i := f.map_mulVec g.val x i
        _ = (1 *ᵥ (f ∘ x)) i := congrArg (fun M => (M *ᵥ (f ∘ x)) i) ha
        _ = _ := by rw [one_mulVec];rfl
    change (g.val.mulVec x i).1 ∈ additiveInfinityCell K
    rw [hh]
    exact (hx i (Set.mem_univ _)).1
  · let f := RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
    change f (g.val.mulVec x i) ∈ (additiveIntegralMap (𝓞 K) K).range
    have hh : f (g.val.mulVec x i) = (g.val.map f *ᵥ (f ∘ x)) i := f.map_mulVec g.val x i
    rw [hh]
    change (∑ j, (g.val i j).2 * (x j).2) ∈ (additiveIntegralMap (𝓞 K) K).range
    apply Subring.sum_mem
    intro j _
    exact Subring.mul_mem _ (hf i j) (hx j (Set.mem_univ _)).2

end
end Matrices
