module

public import Proofs.Hamming

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Finset

variable {V A C : Type} [Fintype V]

def colour (x : V → C) (c : C) := univ.filter (fun v => x v = c)

def exits (a b : Equiv.Perm V) (E : Finset V) :=
  E.filter (fun v => a v ∉ E ∨ b v ∉ E)

/-- Uniform vertex expansion separately on each true colour class. -/
def expands (x : V → C) (a b : Equiv.Perm V) (k : ℕ) :=
  (∀ v, x (a v) = x v ∧ x (b v) = x v) ∧
  ∀ c, ∀ E ⊆ colour x c, 2 * E.card ≤ (colour x c).card → E.card ≤ k * (exits a b E).card

def disagreements (y : V → A) (a b : Equiv.Perm V) :=
  univ.filter fun v => y (a v) ≠ y v ∨ y (b v) ≠ y v

lemma colour_eq {x : V → C} {c : C} {v : V} : v ∈ colour x c ↔ x v = c := by
  simp [colour]

lemma colour_disjoint {x : V → C} {c d : C} (h : c ≠ d) :
    Disjoint (colour x c) (colour x d) := by
  exact disjoint_left.mpr fun _ he hf => h ((colour_eq.mp he).symm.trans (colour_eq.mp hf))

variable [Fintype C] [Fintype A] [Nonempty A]

theorem repair (x : V → C) (y : V → A) (a b : Equiv.Perm V) (k : ℕ)
    (hx : expands x a b k) :
    ∃ f : C → A, mismatch (f ∘ x) y ≤ k * (disagreements y a b).card := by
  let z := fun v => (x v,y v)
  have he (c : C) := exists_max_image univ (fun j => (colour z (c,j)).card) univ_nonempty
  choose f _ hf using he
  let D := univ.filter (fun v => (f ∘ x) v ≠ y v)
  let bad := disagreements y a b
  refine ⟨f,?_⟩
  change D.card ≤ k * bad.card
  have split (t : Finset V) : t.card = ∑ i, (t.filter (fun v => z v = i)).card := by
    rw [sum_card_fiberwise_eq_card_filter]; simp
  rw [split D,split bad,Finset.mul_sum]
  apply sum_le_sum
  rintro ⟨c,j⟩ _
  by_cases e : j = f c
  · have hz : (D.filter (fun v => z v = (c,j))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v
      simp only [D,mem_filter,z,Prod.mk.injEq,Function.comp_apply]
      rintro ⟨⟨_,h⟩,he,hf⟩
      exact h (by rw [he,hf,e])
    rw [hz,card_empty]; exact Nat.zero_le _
  have sub (j : A) : colour z (c,j) ⊆ colour x c := by
    intro v hv
    exact colour_eq.mpr (congrArg Prod.fst (colour_eq.mp hv))
  have small : 2 * (colour z (c,j)).card ≤ (colour x c).card := by
    have hu := card_le_card (union_subset (sub j) (sub (f c)))
    rw [card_union_of_disjoint (colour_disjoint (by simp [e]))] at hu
    have h := hf c j (mem_univ _)
    omega
  have hb : exits a b (colour z (c,j)) ⊆ bad.filter (fun v => z v = (c,j)) := by
    intro v hv
    obtain ⟨hc,he⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,colour_eq.mp hc⟩
    rw [← colour_eq.mp hc] at he
    simpa [colour_eq,z,(hx.1 v).1,(hx.1 v).2] using he
  apply le_trans _ ((hx.2 _ _ (sub j) small).trans (Nat.mul_le_mul_left k (card_le_card hb)))
  exact card_le_card fun _ h => colour_eq.mpr (mem_filter.mp h).2

omit [Fintype C] in
lemma charge {x y : V → C} (f : C → C) (c : C) (E : Finset V)
    (h : ∀ v ∈ E, f (x v) = c) : E.card ≤ (colour y c).card + mismatch (f ∘ x) y := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro v hv
  by_cases e : y v = c
  · exact mem_union_left _ (colour_eq.mpr e)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun he => e (he.symm.trans (h v hv))⟩)

/-- Quantitative version of §4. Frequencies at most m can be
discarded, and the remaining labels are separated from all others. -/
theorem finite_recovery [Nonempty C] (x y : V → C) (a b : Equiv.Perm V)
    (k e m : ℕ) (hx : expands x a b k)
    (hh : ∀ c, (colour y c).card ≤ (colour x c).card + e)
    (hsize : e + k * (disagreements y a b).card ≤ m)
    (hgap : ∀ c d, c ≠ d → m < (colour x c).card →
      (colour x d).card + m < (colour x c).card ∨ (colour x c).card < (colour x d).card) :
    mismatch x y ≤ k * (disagreements y a b).card +
      (univ.filter fun v => (colour x (x v)).card ≤ m).card := by
  obtain ⟨f,hf⟩ := repair x y a b k hx
  let D := univ.filter fun c => f c ≠ c ∧ m < (colour x c).card
  have hn : D = ∅ := by
    by_contra he
    obtain ⟨c,hc,hmax⟩ := exists_max_image D (fun c => (colour x c).card)
      (nonempty_iff_ne_empty.mpr he)
    obtain ⟨h1,h2⟩ := (mem_filter.mp hc).2
    have hu := charge (x:=x) (y:=y) f (f c) (colour x c)
      (fun _ hv => congrArg f (colour_eq.mp hv))
    have ht := hh (f c)
    have hlt : (colour x c).card < (colour x (f c)).card := by
      rcases hgap _ _ h1.symm h2 with h | h
      · omega
      exact h
    have hfx : f (f c) = f c := by
      by_contra h
      exact hlt.not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _,h,h2.trans hlt⟩))
    have hl := charge (x:=x) (y:=y) f (f c) (colour x c ∪ colour x (f c)) (by
      intro v hv
      rcases mem_union.mp hv with h | h
      · exact congrArg f (colour_eq.mp h)
      · rw [colour_eq.mp h,hfx])
    rw [card_union_of_disjoint (colour_disjoint h1.symm)] at hl
    omega
  apply le_trans _ (Nat.add_le_add_right hf _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro v hv
  by_cases he : (colour x (x v)).card ≤ m
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  have he' : f (x v) = x v := by
    by_contra h
    exact (eq_empty_iff_forall_notMem.mp hn (x v))
      (mem_filter.mpr ⟨mem_univ _,h,lt_of_not_ge he⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fun h =>
    (mem_filter.mp hv).2 (he'.symm.trans h)⟩)

end SoficEntropy
