module

public import Proofs.Gains.Window

/-! The two splices change exactly the active mask of the isolated
factor. Every other clean block is unchanged, and the window contains
no dirty target. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i k l e f : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v t : Coord}
    {z y x w : Mask}

lemma sum_marks (s : z ⊆ range B) (v : Coord) :
    ∑ e ∈ range B, mark z e * c.col e v = ∑ e ∈ z, c.col e v := by
  simp only [mark,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr s]

namespace Reps
variable (r : Reps c)

lemma same_entry (h : i ∈ r.good) (p : Local c z) (q : Local c y)
    (l : ∀ u : Coord, u.1 = i → (u ∈ c.lab z ↔ u ∈ c.lab y)) (m : e ∈ r.group i) :
    mark z e = mark y e := by
  have f : e ∈ r.mask i z ↔ e ∈ r.mask i y := by rw [r.same h p q l]
  simp only [mask,mem_inter,m,and_true] at f
  simp [mark,f]

lemma slice (h : u.1 ∈ r.good) (k₀ : k ∈ r.good) (l₀ : l ∈ r.good)
    (k₁ : r.anchor k < r.anchor u.1) (l₁ : r.anchor u.1 < r.anchor l)
    (clear : r.gap k = r.gap l)
    (p : Local c z) (q : Local c y) (m : c.lab z = {u,v,t}) (n : c.lab y = {v,t})
    (d : u.1 ≠ v.1) (g : u.1 ≠ t.1)
    (w₀ : Path a w)
    (swap : ∀ e, (e ∈ w ↔ if r.anchor k < e ∧ e ≤ r.anchor l then e ∈ z else e ∈ y))
    (e : ℕ) (s : Coord) :
    mark w e * c.col e s = mark y e * c.col e s + mark (r.mask u.1 z) e * c.col e s := by
  have inside (he : e ∈ r.group u.1) : r.anchor k < e ∧ e < r.anchor l :=
    ⟨r.ordered_group k₀ h k₁ (r.anchor_mem _) he,r.ordered_group h l₀ l₁ he (r.anchor_mem _)⟩
  by_cases he : e ∈ r.group u.1
  · have eq := swap e
    rw [ite_eq_left ⟨(inside he).1,(inside he).2.le⟩] at eq
    have blank := r.blank h q (by
      intro b hb
      rw [n,mem_insert,mem_singleton]
      rintro (a|a)
      · exact d (hb.symm.trans (congrArg Prod.fst a))
      exact g (hb.symm.trans (congrArg Prod.fst a)))
    have ne : e ∉ y := fun v => notMem_empty e
      (blank ▸ (mem_inter.mpr ⟨v,he⟩ : e ∈ r.mask u.1 y))
    simp [mark,mask,he,eq,ne]
  have zero : mark (r.mask u.1 z) e = 0 := mark_zero.mpr fun t => he (mem_inter.mp t).2
  rw [zero,zero_mul,add_zero]
  by_cases edge : e ∈ r.cleanEdges
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp edge
    have nb : b.1 ≠ u.1 := fun eq => he (eq ▸ r.in_group b)
    have same := r.same_entry (mem_axes.mp hb) p q (by
      intro a ha
      have ne : a ≠ u := fun t => nb (ha.symm.trans (congrArg Prod.fst t))
      simp [m,n,ne]) (r.in_group b)
    have eq := swap (r.id b)
    split at eq
    · rw [←same];simp [mark,eq]
    simp [mark,eq]
  have eq := swap e
  split at eq
  case isFalse => simp [mark,eq]
  rename_i pos
  have ne : e ≠ r.anchor l := by
    rintro rfl
    exact edge (mem_image.mpr ⟨(l,0),mem_axes.mpr l₀,rfl⟩)
  have short : e ∉ long a (threshold b.s) B := fun a =>
    r.gap_clear clear pos.1.le (lt_of_le_of_ne pos.2 ne) (mem_sdiff.mpr ⟨a,edge⟩)
  by_cases t : c.col e s = 0
  · rw [t,mul_zero,mul_zero]
  have miss : e ∉ w := fun f => short (c.live_long w₀ f ⟨s,t⟩)
  have miss' : e ∉ y := fun f => short (c.live_long q.1 f ⟨s,t⟩)
  simp [mark,miss,miss']

end Reps
end ChainLengths.Gains
