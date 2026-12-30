module
public import Proofs.Necessity.Rank
public import Proofs.Faces
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {ι : Type} [Fintype ι] {P F S : Set (ι → ℝ)}
  {x y z : ι → ℝ} {D : ℕ} {f : (ι → ℝ) →ₗ[ℝ] ℝ}

theorem mono (sub : S ⊆ P) : dim S ≤ dim P :=
  Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ sub))

omit [Fintype ι] in
theorem level (hx : x ∈ S) (he : ∀ y ∈ S, f y = f x) : vectorSpan ℝ S ≤ f.ker := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx,Submodule.span_le]
  rintro _ ⟨y,hy,rfl⟩
  change f (y-x) = 0
  rw [ map_sub, he y hy,sub_self]

theorem separate (hx : x ∈ S) (hp : x ∈ P) (lt : dim S < dim P) :
    ∃ g : (ι → ℝ) →ₗ[ℝ] ℝ, (∀ z ∈ S, g z = g x) ∧ ∃ y ∈ P, g x < g y := by
  have hn : ¬ vectorSpan ℝ P ≤ vectorSpan ℝ S := by
    unfold dim at lt
    rw [direction_affineSpan,direction_affineSpan] at lt
    exact fun h => lt.not_ge (Submodule.finrank_mono h)
  rw [vectorSpan_eq_span_vsub_set_right ℝ hp,Submodule.span_le,Set.not_subset] at hn
  obtain ⟨_,⟨y,hy,rfl⟩,hne⟩ := hn
  obtain ⟨g,hg,hk⟩ := Submodule.exists_le_ker_of_notMem hne
  have eq (z) (hz : z ∈ S) : g z = g x := by
    simpa [LinearMap.mem_ker,vsub_eq_sub,sub_eq_zero] using hk (vsub_mem_vectorSpan ℝ hz hx)
  change g (y-x) ≠ 0 at hg
  rw [map_sub,sub_ne_zero] at hg
  rcases hg.lt_or_gt with h|h
  · exact ⟨-g,fun z hz => by simp [eq z hz],y,hy,by simp [h]⟩
  exact ⟨g,eq,y,hy,h⟩

omit [Fintype ι] in
theorem linear_face (hp : Convex ℝ P) (hx : x ∈ P) (hm : ∀ z ∈ P, f z ≤ f x) :
    Face P {z ∈ P | f z = f x} := by
  refine ⟨⟨x,hx,rfl⟩,?_,⟨fun _ h => h.1,?_⟩⟩
  · intro y hy z hz a b ha hb ht
    refine ⟨hp hy.1 hz.1 ha hb ht,?_⟩
    rw [map_add,map_smul,map_smul,hy.2,hz.2,← add_smul,ht,one_smul]
  rintro y hy z hz _ ⟨_,eq⟩ ⟨a,b,ha,hb,ht,rfl⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at eq
  refine ⟨hy,(hm y hy).eq_of_not_lt fun h => ?_⟩
  have u := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
    (mul_le_mul_of_nonneg_left (hm z hz) hb.le)
  rw [eq,← add_mul,ht,one_mul] at u
  exact u.false

theorem dim_strict (hx : x ∈ P) (hy : y ∈ P) (lt : f y < f x) :
    dim {z ∈ P | f z = f x} < dim P := by
  unfold dim
  rw [direction_affineSpan,direction_affineSpan]
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨vectorSpan_mono _ (fun z hz => hz.1),fun h => ?_⟩
  have u := level (S:={z ∈ P | f z = f x}) (f:=f) ⟨hx,rfl⟩
    (fun z hz => hz.2) (h (vsub_mem_vectorSpan ℝ hy hx))
  rw [LinearMap.mem_ker,vsub_eq_sub,map_sub,sub_eq_zero] at u
  exact lt.ne u

end EhrhartCaps.Nec
