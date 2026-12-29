module

public import Proofs.Dimension

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open scoped ENNReal

section
variable {B : Type u} [CommRing B]
set_option maxHeartbeats 250000 in
theorem general_length (L : Dimension B) (A : X.Subcomplex) (α : homology B A m)
    (c : Chains B X m) (hc : RelativeCycle A c) (hα : (relations B A m).mkQ c = α.val)
    (ε : ℕ) :
    ∑ d ∈ degrees m ε, L.size (capImage A α d) ≤ ∑ j : c.support, L.size ↥(B ∙ c j) := by
  let s := degrees m ε
  let W := fun d => (word c d).range
  let b := fun d => readBack A c (m-d)
  have he (d : ℕ) (hd : d ∈ s) : d ≤ m ∧ d % 2 = ε :=
    ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1), (mem_filter.mp hd).2⟩
  have h : ∀ i ∈ s, ∀ j ∈ s, i < j → W i ≤ (b j).ker := by
    rintro i hi j hj hij _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (lower_zero A c hc i j hij (he j hj).1
      ((he i hi).2.trans (he j hj).2.symm) a)
  have hlo : (∑ d ∈ s, L.size (capImage A α d)) = ∑ d ∈ s, L.size ((W d).map (b d)) := by
    refine sum_congr rfl fun d hd => ?_
    rw [capImage_eq A α c hα d (he d hd).1, cap, LinearMap.range_comp]
  have H := L.layers (M := ↥c.support → B) (T := fun i => ModBoundaries B A (m-i)) W b s h
  apply le_trans hlo.le
  apply le_trans H
  refine L.coords (fun j : c.support => B ∙ c j) univ (s.sup W).subtype ?_ ?_
  · intro x j
    exact Submodule.mem_pi.mp (layers_weighted c s x.property) j (Set.mem_univ _)
  · intro x hx
    exact Subtype.ext (funext fun j => hx j (mem_univ _))

set_option maxHeartbeats 250000 in
theorem Transport.general_length (S : Transport X B t) (L : Dimension B)
    (A : X.Subcomplex) (α : homology B A m) (c : Chains B X m)
    (hc : RelativeCycle A c) (hα : (relations B A m).mkQ c = α.val) (ε : ℕ) :
    ∑ d ∈ degrees m ε, L.size (S.image A α d) ≤ t * ∑ j : c.support, L.size ↥(B ∙ c j) := by
  let s := degrees m ε
  let W := fun d => (S.eval c d).range
  let b := fun d => S.read A c (m-d)
  have he (d : ℕ) (hd : d ∈ s) : d ≤ m ∧ d % 2 = ε :=
    ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1), (mem_filter.mp hd).2⟩
  have h : ∀ i ∈ s, ∀ j ∈ s, i < j → W i ≤ (b j).ker := by
    rintro i hi j hj hij _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (S.lower_zero A c hc i j hij (he j hj).1
      ((he i hi).2.trans (he j hj).2.symm) a)
  have hlo : (∑ d ∈ s, L.size (S.image A α d)) = ∑ d ∈ s, L.size ((W d).map (b d)) := by
    refine sum_congr rfl fun d hd => ?_
    rw [S.image_eq A α c hα d (he d hd).1, capL, LinearMap.range_comp]
  have H := L.layers (M := ↥c.support → Fin t → B) (T := fun i => S.Target A (m-i)) W b s h
  apply le_trans hlo.le
  apply le_trans H
  let J := fun j : c.support => Submodule.pi Set.univ (fun _ : Fin t => B ∙ c j)
  have hj (j : c.support) : L.size (J j) ≤ t * L.size ↥(B ∙ c j) := by
    have hc' : L.size (J j) ≤ ∑ _ : Fin t, L.size ↥(B ∙ c j) :=
      L.coords (M := ↥(J j)) (N := B) (fun _ : Fin t => B ∙ c j) univ (J j).subtype
        (fun x k => Submodule.mem_pi.mp x.property k (Set.mem_univ _))
        (fun _ hx => Subtype.ext (funext fun k => hx k (mem_univ _)))
    simpa [nsmul_eq_mul] using hc'
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum (fun j _ => hj j))
  refine L.coords (M := ↥(s.sup W)) (N := Fin t → B) J univ (s.sup W).subtype ?_ ?_
  · have hw (j : c.support) : s.sup W ≤ (J j).comap (LinearMap.proj j) := by
      refine Finset.sup_le ?_
      rintro d _ _ ⟨a,rfl⟩
      apply Submodule.mem_pi.mpr
      intro k _
      exact Submodule.mem_span_singleton.mpr ⟨a.val (front d j.val) k, mul_comm _ _⟩
    exact fun x j => hw j x.property
  · intro x hx
    exact Subtype.ext (funext fun j => hx j (mem_univ _))
end

end
end CapVolume
