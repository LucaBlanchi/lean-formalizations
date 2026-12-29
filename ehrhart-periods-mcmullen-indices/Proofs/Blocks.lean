module

public import Proofs.Grid
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

/-! Generators, lattice points, and the coordinate blocks used in the cap construction. -/

@[expose] public section
namespace EhrhartCaps
open Set
variable {ι J : Type} {P Q : Set (ι → ℝ)} {T : Set (J → ℝ)} {D : ℕ}

theorem hull_image {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    (f : E → F) (hf : ∀ (x y : E) (u v : ℝ), u+v=1 →
      f (u • x + v • y) = u • f x + v • f y) (s : Set E) :
    f '' convexHull ℝ s = convexHull ℝ (f '' s) := by
  apply Subset.antisymm
  · rw [image_subset_iff]
    refine convexHull_min (fun x hx => subset_convexHull ℝ _ (mem_image_of_mem f hx)) ?_
    intro x hx y hy u v hu hv he
    rw [mem_preimage,hf _ _ _ _ he]
    exact convex_convexHull ℝ _ hx hy hu hv he
  · refine convexHull_min (image_mono (subset_convexHull ℝ s)) ?_
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ u v hu hv he
    exact ⟨_,convex_convexHull ℝ _ hx hy hu hv he,hf _ _ _ _ he⟩

namespace Polytope
theorem of_set (S : Set (ι → ℝ)) (h : S.Finite) (hg : ∀ x ∈ S, Grid ((D:ℝ) • x)) :
    Polytope (convexHull ℝ S) D := by
  classical
  exact ⟨h.toFinset,by simp,by simpa using hg⟩

theorem single (x : ι → ℝ) (h : Grid ((D:ℝ) • x)) : Polytope {x} D := by
  classical
  exact ⟨{x},by simp,by simpa⟩

theorem hull_union (hp : Polytope P D) (hq : Polytope Q D) :
    Polytope (convexHull ℝ (P ∪ Q)) D := by
  obtain ⟨v,rfl,hv⟩ := hp
  obtain ⟨w,rfl,hw⟩ := hq
  have eq : convexHull ℝ (convexHull ℝ (v:Set (ι → ℝ)) ∪ convexHull ℝ (w:Set (ι → ℝ))) =
      convexHull ℝ ((v:Set (ι → ℝ)) ∪ (w:Set (ι → ℝ))) :=
    by rw [convexHull_convexHull_union_left,convexHull_convexHull_union_right]
  rw [eq]
  exact of_set _ (v.finite_toSet.union w.finite_toSet) (fun x hx => hx.elim (hv x) (hw x))

theorem image (hp : Polytope P D) (f : (ι → ℝ) → (J → ℝ))
    (hf : ∀ x y (u v : ℝ), u+v=1 → f (u • x + v • y) = u • f x + v • f y)
    (hg : ∀ x, Grid ((D:ℝ) • x) → Grid ((D:ℝ) • f x)) : Polytope (f '' P) D := by
  obtain ⟨S,rfl,hS⟩ := hp
  rw [hull_image f hf]
  apply of_set _ (S.finite_toSet.image f)
  rintro _ ⟨x,hx,rfl⟩
  exact hg x (hS x hx)

end Polytope

def glue (v : (ι → ℝ) × (J → ℝ)) : ι ⊕ J → ℝ := Sum.elim v.1 v.2

@[simp] theorem glue_inl (x : ι → ℝ) (y : J → ℝ) (i : ι) : glue (x,y) (.inl i) = x i := rfl
@[simp] theorem glue_inr (x : ι → ℝ) (y : J → ℝ) (j : J) : glue (x,y) (.inr j) = y j := rfl

theorem glue_inj : Function.Injective (glue (ι:=ι) (J:=J)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  exact Prod.ext (funext fun i => congrFun h (.inl i)) (funext fun i => congrFun h (.inr i))

def join (P : Set (ι → ℝ)) (T : Set (J → ℝ)) : Set (ι ⊕ J → ℝ) :=
  {v | v ∘ Sum.inl ∈ P ∧ v ∘ Sum.inr ∈ T}

theorem join_eq : join P T = glue '' (P ×ˢ T) := by
  ext x
  constructor
  · intro h
    exact ⟨(x ∘ Sum.inl,x ∘ Sum.inr),⟨h.1,h.2⟩,by ext i;cases i <;>rfl⟩
  · rintro ⟨⟨u,v⟩,h,rfl⟩
    exact h

theorem Polytope.join (hp : Polytope P D) (ht : Polytope T D) :
    Polytope (EhrhartCaps.join P T) D := by
  obtain ⟨S,rfl,hS⟩ := hp
  obtain ⟨B,rfl,hB⟩ := ht
  rw [join_eq,← convexHull_prod,hull_image glue]
  · apply of_set _ ((S.finite_toSet.prod B.finite_toSet).image glue)
    rintro _ ⟨⟨x,y⟩,h,rfl⟩ (i|j)
    · exact hS x h.1 i
    · exact hB y h.2 j
  · intro x y u v _
    ext i;cases i <;>rfl

def lattice (P : Set (ι → ℝ)) : Set (ι → ℝ) := {x | Grid x ∧ x ∈ P}

theorem lattice_join : lattice (join P T) = glue '' (lattice P ×ˢ lattice T) := by
  ext x
  constructor
  · rintro ⟨h,hp,ht⟩
    exact ⟨(x ∘ Sum.inl,x ∘ Sum.inr),
      ⟨⟨fun i => h (.inl i),hp⟩,⟨fun i => h (.inr i),ht⟩⟩,by ext i;cases i <;>rfl⟩
  · rintro ⟨⟨u,v⟩,h,rfl⟩
    exact ⟨fun i => by cases i with
      | inl i => exact h.1.1 i
      | inr j => exact h.2.1 j,h.1.2,h.2.2⟩

def box (ι : Type) (l r : ℝ) := {x : ι → ℝ | ∀ i, l ≤ x i ∧ x i ≤ r}

theorem box_poly [Finite ι] (l r : ℤ) (h : l ≤ r) : Polytope (box ι l r) 1 := by
  have eq : box ι l r = convexHull ℝ ((univ : Set ι).pi (fun _ => {(l:ℝ),(r:ℝ)})) := by
    rw [convexHull_pi]
    ext x
    simp [box,convexHull_pair,segment_eq_Icc (show (l:ℝ) ≤ r by exact_mod_cast h),Pi.le_def,forall_and]
  rw [eq]
  apply Polytope.of_set
  · exact (Finite.pi' (fun _ => (finite_singleton (r:ℝ)).insert (l:ℝ))).subset
      (fun x hx i => hx i (mem_univ i))
  · intro x hx
    rw [Nat.cast_one,one_smul]
    intro i
    rcases hx i (mem_univ i) with h|h
    · exact ⟨l,h⟩
    · exact ⟨r,h⟩

theorem box_count [Fintype ι] (l r : ℤ) :
    (lattice (box ι l r)).Finite ∧ (lattice (box ι l r)).ncard =
      (r + 1 - l).toNat ^ Fintype.card ι := by
  classical
  let f : (ι → Finset.Icc l r) → (ι → ℝ) := fun x i => ((x i).val:ℝ)
  have he : lattice (box ι l r) = Set.range f := by
    ext x
    constructor
    · rintro ⟨hx,h⟩
      choose z hz using hx
      have h' (i : ι) : z i ∈ Finset.Icc l r := by
        have hi := h i
        rw [hz i] at hi
        rwa [Finset.mem_Icc,← Int.cast_le (R:=ℝ), ← Int.cast_le (R:=ℝ)]
      exact ⟨fun i => ⟨z i,h' i⟩,funext fun i => (hz i).symm⟩
    · rintro ⟨z,rfl⟩
      exact ⟨fun i => ⟨_,rfl⟩,fun i => by
        simpa [f] using (Finset.mem_Icc.mp (z i).property)⟩
  have hinj : Function.Injective f := by
    intro x y h
    exact funext fun i => Subtype.ext (Int.cast_injective (α:=ℝ) (congrFun h i))
  rw [he,ncard_range_of_injective hinj]
  exact ⟨finite_range _,by rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe,Int.card_Icc]⟩
end EhrhartCaps
