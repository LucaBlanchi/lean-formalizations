module

public import Proofs.Gains.Patterns

/-! Splitting a label into its independent contributions. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {u v w : Coord} {I : Finset ℕ} {S : Pattern} {A : Label} {i j : ℕ}

lemma split_origin (h : i ∉ I) (a : A ∈ all I) (g : u ∈ A) : u.1 ≠ i := by
  intro d
  exact h (d ▸ mem_axes.mp ((mem_all.mp a).1 g))

lemma split_part (h : i ∉ I) (a : A ∈ all I) (S : Pattern) :
    part i (line i S ∪ A) = S := by
  ext k
  have ne : (i,k) ∉ A := fun m => split_origin h a m rfl
  simp [ne]

lemma split_rest (h : j ≠ i) (A : Label) (S : Pattern) :
    part j (line i S ∪ A) = part j A := by
  ext k;simp [h]

lemma split_bonus (h : i ∉ I) (a : A ∈ all I) (S : Pattern) :
    bonus (insert i I) (line i S ∪ A) = pairBit S + bonus I A := by
  rw [bonus,sum_insert h,split_part h a]
  congr 1
  exact sum_congr rfl fun j hj => by rw [split_rest (by rintro rfl;contradiction)]

lemma split_total (h : i ∉ I) (a : A ∈ all I) (S : Pattern) (P : Coord → ℕ) :
    total P (line i S ∪ A) = (∑ k ∈ S, P (i,k)) + total P A := by
  have d : Disjoint (line i S) A :=
    disjoint_left.mpr fun _ m l => split_origin h a l (mem_line.mp m).1
  unfold total
  rw [sum_union d,line,sum_image]
  exact fun _ _ _ _ e => congrArg Prod.snd e

lemma split_merge (h : i ∉ I) (a : A ∈ all I) (g : S ∈ patterns) :
    line i S ∪ A ∈ all (insert i I) := by
  refine mem_all.mpr ⟨?_,?_⟩
  · intro u hu
    rw [mem_axes,mem_insert]
    exact (mem_union.mp hu).imp (fun m => (mem_line.mp m).1)
      (fun m => mem_axes.mp ((mem_all.mp a).1 m))
  intro j hj
  rcases mem_insert.mp hj with rfl|l
  · rwa [split_part h a]
  rw [split_rest (by rintro rfl;contradiction)]
  exact (mem_all.mp a).2 _ l

def join (i : ℕ) (p : Pattern × Label) := line i p.1 ∪ p.2

lemma split_all (h : i ∉ I) :
    all (insert i I) = (patterns ×ˢ all I).image (join i) := by
  ext A
  constructor
  · intro a
    obtain ⟨sub,ok⟩ := mem_all.mp a
    let D := A.filter fun u => u.1 ≠ i
    have d : D ∈ all I := by
      refine mem_all.mpr ⟨?_,?_⟩
      · intro u hu
        obtain ⟨l,p⟩ := mem_filter.mp hu
        exact mem_axes.mpr ((mem_insert.mp (mem_axes.mp (sub l))).resolve_left p)
      intro j hj
      have ne : j ≠ i := by rintro rfl;contradiction
      have e : part j D = part j A := by ext k;simp [D,ne]
      rw [e];exact ok _ (mem_insert_of_mem hj)
    refine mem_image.mpr ⟨(part i A,D),mem_product.mpr ⟨ok _ (mem_insert_self _ _),d⟩,?_⟩
    ext ⟨j,k⟩
    simp [join,D]
    by_cases e : j = i <;> simp [e]
  intro t
  obtain ⟨⟨S,E⟩,m,rfl⟩ := mem_image.mp t
  exact split_merge h (mem_product.mp m).2 (mem_product.mp m).1

lemma join_inj (h : i ∉ I) : Set.InjOn (join i) (patterns ×ˢ all I : Finset _) := by
  rintro ⟨s,x⟩ hs ⟨t,y⟩ ht eq
  have a : x ∈ all I := (mem_product.mp hs).2
  have d : y ∈ all I := (mem_product.mp ht).2
  change line i s ∪ x = line i t ∪ y at eq
  have e := congrArg (part i) eq
  rw [split_part h a,split_part h d] at e
  refine Prod.ext e ?_
  ext u
  by_cases q : u.1 = i
  · exact iff_of_false (fun g => split_origin h a g q) (fun g => split_origin h d g q)
  have f : u ∈ line i s ∪ x ↔ u ∈ line i t ∪ y := by rw [eq]
  simpa [q] using f

lemma all_empty : all ∅ = {∅} := by
  ext A
  simp [mem_all,axes]

end ChainLengths.Gains
