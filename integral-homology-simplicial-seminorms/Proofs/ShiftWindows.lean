module

public import Proofs.Shift

@[expose] public section

namespace ZeroSeminorm.Encoding

open Finset

abbrev Pattern := List (ℤ × ℕ × ℤ × ℤ)
def radius (p : Pattern) := ∑ a ∈ p.toFinset, (a.1.natAbs + a.2.1 + 1)
def window (n : ℕ) := ((List.range (n+1)).map Nat.cast : List ℤ).product (List.range n)
def boxes (D : Data) (i : ℕ) :=
  ((Icc (-(D.R i:ℤ)) (D.R i)).sort).product ((Icc (-margin D D.r i) (margin D D.r i)).sort)
def patches (D : Data) : List (ℤ × ℕ) → List Point
  | [] => [fun _ _ => (0,0)]
  | a::l => (patches D l).flatMap fun y => (boxes D a.2).map fun v =>
      fun t i => if (t,i) = a then v else y t i
def occurs (D : Data) (p : Pattern) : Bool :=
  let n := radius p
  (patches D (window (2*n))).any fun y =>
    accepts D (2*n) y && p.all fun a => decide (y (a.1+n) a.2.1 = a.2.2)

variable {D : Data} {x : Point} {p : Pattern}

theorem patches_complete (h : x ∈ space D) (l : List (ℤ × ℕ)) :
    ∃ y ∈ patches D l, ∀ a ∈ l, y a.1 a.2 = x a.1 a.2 := by
  induction l with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons a l ih =>
    obtain ⟨y,hy,he⟩ := ih
    have H := h.1 a.1 a.2
    have hb : x a.1 a.2 ∈ boxes D a.2 := by
      rw [← Prod.eta (x a.1 a.2)]
      apply List.mem_product.mpr
      simpa only [primary,height,mem_sort,mem_Icc,← abs_le] using And.intro H.1 H.2.1
    refine ⟨_,List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨_,hb,rfl⟩⟩,?_⟩
    intro b hb'
    split
    · rename_i h; change b = a at h; subst b; rfl
    · rename_i h; exact he b ((List.mem_cons.mp hb').resolve_left h)

theorem radius_bound (a) (ha : a ∈ p) :
    0 ≤ a.1 + (radius p:ℤ) ∧ a.1 + (radius p:ℤ) < (↑(2*radius p:ℕ):ℤ) ∧ a.2.1 < 2*radius p := by
  have H : a.1.natAbs + a.2.1 + 1 ≤ radius p :=
    single_le_sum (f:=fun a : ℤ × ℕ × ℤ × ℤ => a.1.natAbs + a.2.1 + 1)
      (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr ha)
  omega

theorem padded_complete (h : x ∈ space D) (n : ℕ) :
    ∃ y ∈ patches D (window n), ∀ t ∈ Icc (0:ℤ) n, ∀ i ∈ range n, y t i = x t i := by
  obtain ⟨y,hy,he⟩ := patches_complete h (window n)
  refine ⟨y,hy,fun t ht i hi => he (t,i) ?_⟩
  apply List.mem_product.mpr
  rw [mem_Icc] at ht
  exact ⟨List.mem_map.mpr ⟨t.toNat,List.mem_range.mpr (by omega),by omega⟩,
    List.mem_range.mpr (mem_range.mp hi)⟩

theorem finite_test (D : Data) (p : Pattern) :
    occurs D p = true ↔ ∃ x ∈ space D, ∀ a ∈ p, x a.1 a.2.1 = a.2.2 := by
  simp only [occurs,List.any_eq_true,Bool.and_eq_true,occurrence,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨y,_,⟨x,hx,h⟩,he⟩
    refine ⟨_,shift_mem hx (radius p),?_⟩
    intro a ha
    obtain ⟨h0,h1,hi⟩ := radius_bound a ha
    apply Eq.trans _ (he a ha)
    exact Prod.ext (h.1 _ (mem_Ico.mpr ⟨h0,h1⟩) _ (mem_range.mpr hi))
      (h.2 _ (mem_Icc.mpr ⟨h0,h1.le⟩) _ (mem_range.mpr hi))
  · rintro ⟨x,hx,h⟩
    have H := shift_mem hx (-(radius p:ℤ))
    obtain ⟨y,hy,he⟩ := padded_complete H (2*radius p)
    refine ⟨y,hy,⟨_,H,?_,?_⟩,?_⟩
    · exact fun t ht i hi => congrArg Prod.fst
        (he t (Ico_subset_Icc_self ht) i hi).symm
    · exact fun t ht i hi => congrArg Prod.snd (he t ht i hi).symm
    · intro a ha
      obtain ⟨h0,h1,hi⟩ := radius_bound a ha
      rw [he _ (mem_Icc.mpr ⟨h0,h1.le⟩) _ (mem_range.mpr hi),shift,add_neg_cancel_right,h _ ha]

end ZeroSeminorm.Encoding
