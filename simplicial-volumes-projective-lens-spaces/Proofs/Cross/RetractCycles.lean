module

public import Proofs.Cross.Triangle

/-! Splitting off the kernel without a finite-generation hypothesis. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

namespace Triangular
variable {M : Type} [AddCommGroup M] {f : M →ₗ[ℤ] (ι →₀ ℤ)} {v : ι → M}

lemma eliminate [LinearOrder ι] [ord : WellFoundedLT ι] (h : ∀ i, Below f i (v i))
    (g : ∀ i x, Below f i x → f (v i) i ∣ f x i) (x : M) :
    ∃ w : ι →₀ ℤ, f x = f (Finsupp.linearCombination ℤ v w) := by
  let L := Finsupp.linearCombination ℤ v
  have t (i : ι) : ∀ z, Below f i z → ∃ w, f z = f (L w) := by
    induction i using ord.induction with
    | ind i ih =>
      intro z e
      obtain ⟨a,q⟩ := g i z e
      let y := z - a • v i
      have j (k : ι) (u : k ∈ (f y).support) : k < i := by
        by_contra! p
        apply Finsupp.mem_support_iff.mp u
        rcases p.eq_or_lt with rfl|b
        · simp [y,q,mul_comm]
        simp [y,e k b,h i k b]
      obtain ⟨w,m⟩ : ∃ w, f y = f (L w) := by
        rcases (f y).support.eq_empty_or_nonempty with u|u
        · exact ⟨0,by simp [Finsupp.support_eq_empty.mp u]⟩
        obtain ⟨k,s,b⟩ := exists_max_image _ id u
        exact ih k (j k s) y fun j l =>
          Finsupp.notMem_support_iff.mp fun r => l.not_ge (b j r)
      refine ⟨w+Finsupp.single i a,?_⟩
      rw [map_add,map_add,←m]
      simp [L,y]
  rcases (f x).support.eq_empty_or_nonempty with u|u
  · exact ⟨0,by simp [Finsupp.support_eq_empty.mp u]⟩
  obtain ⟨i,_,b⟩ := exists_max_image _ id u
  exact t i x fun j e => Finsupp.notMem_support_iff.mp fun r => e.not_ge (b j r)

lemma split (f : M →ₗ[ℤ] (ι →₀ ℤ)) :
    ∃ p : M →ₗ[ℤ] M, (∀ x, f (p x) = 0) ∧ ∀ x, f x = 0 → p x = x := by
  obtain ⟨_,_⟩ := exists_wellFoundedLT ι
  obtain ⟨v,u⟩ := pivots f
  let L := Finsupp.linearCombination ℤ v
  have e (x) := eliminate (fun i => (u i).1) (fun i => (u i).2.2) x
  choose w t using e
  have t : ∀ x, f x = f (L (w x)) := t
  have j (x y : ι →₀ ℤ) (e : f (L x) = f (L y)) : L x = L y := by
    have d : f (L (x-y)) = 0 := by rw [map_sub,map_sub,e,sub_self]
    have b : L (x-y) = 0 := unique_sum (fun i => (u i).1) (fun i => (u i).2.1)
      (x-y).support (x-y) d
    rwa [map_sub,sub_eq_zero] at b
  let k : M →ₗ[ℤ] M := {
    toFun := fun x => L (w x)
    map_add' := fun x y => by
      rw [←map_add]
      exact j _ _ (by rw [←t,map_add,map_add,map_add,←t,←t])
    map_smul' := fun a x => by
      change L (w (a • x)) = a • L (w x)
      rw [←map_smul]
      exact j _ _ (by rw [←t,map_smul,map_smul,map_smul,←t]) }
  refine ⟨LinearMap.id-k,fun x => ?_,fun x h => ?_⟩
  · change f (x-L (w x)) = 0
    rw [map_sub];exact sub_eq_zero.mpr (t x)
  change x-L (w x) = x
  rw [j (w x) 0 (by rw [←t,h,map_zero,map_zero]),map_zero,sub_zero]

end Triangular

end CyclicBar.Geo
