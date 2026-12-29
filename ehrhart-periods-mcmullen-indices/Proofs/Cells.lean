module

public import Proofs.Lex
public import Proofs.Poly
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EhrhartCaps.Pull
open Finset
variable {ι J : Type} [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n D : ℕ}

def Small (D : ℕ) (m i : J) (r : ℝ) : Prop := r ≤ D ∧ (i=m → r < D)

def Weight (D : ℕ) (m : J) (s A : Finset J) (n : ℕ) (w : J → ℝ) : Prop :=
  Active m s w ∧ ∑ i, w i = (n:ℝ) ∧ ∀ i ∈ A, Small D m i (w i)

def Cell (D : ℕ) (V : J → ι → ℝ) (m : J) (s A : Finset J) (n : ℕ) : Set (ι → ℝ) :=
  {x | Grid x ∧ ∃ w, Weight D m s A n w ∧ bary V w = x}

omit [Fintype J] in
theorem Active.shift (hw : Active m s w) (hi : i ∈ s) :
    Active m s (w + Pi.single i (D:ℝ)) ∧ ¬ Small D m i ((w + Pi.single i (D:ℝ) : J → ℝ) i) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j
    simp only [Pi.add_apply,Pi.single_apply]
    split <;> linarith [hw.1 j, Nat.cast_nonneg (α:=ℝ) D]
  · intro j
    by_cases h : j=i
    · subst j
      exact iff_of_true hi (Or.imp_right (fun h => by simp; exact add_pos_of_pos_of_nonneg h (Nat.cast_nonneg _)) ((hw.2 i).mp hi))
    · simpa [Pi.single_apply,h] using hw.2 j
  · simp only [Small, Pi.add_apply,Pi.single_eq_same]
    rintro ⟨h,h'⟩
    rcases (hw.2 i).mp hi with e|e
    · linarith [h' e,hw.1 i]
    · linarith

omit [Fintype J] in
theorem Active.unshift (hw : Active m s w) (hi : i ∈ s) (h : ¬ Small D m i (w i)) :
    Active m s (w - Pi.single i (D:ℝ)) := by
  have t : (D:ℝ) ≤ w i := by
    by_contra! e
    exact h ⟨e.le,fun _ => e⟩
  constructor
  · intro j
    simp only [Pi.sub_apply,Pi.single_apply]
    split
    · subst j;linarith
    · simpa using hw.1 j
  · intro j
    by_cases e : j=i
    · subst j
      refine iff_of_true hi ?_
      by_cases e : i=m
      · exact .inl e
      · have : (D:ℝ) < w i := by
          by_contra! ht
          exact h ⟨ht,by simp [e]⟩
        exact .inr (by simp [sub_pos,this])
    · simpa [Pi.single_apply,e] using hw.2 j

theorem shift (hw : Weight D m s A n w) (hi : i ∈ s) (ha : i ∉ A) :
    Weight D m s A (n+D) (w+Pi.single i (D:ℝ)) := by
  refine ⟨(hw.1.shift hi).1,?_,?_⟩
  · simp [sum_add_distrib,hw.2.1, Pi.single_apply]
  · intro j hj
    have e : j ≠ i := fun e => ha (e ▸ hj)
    simpa [Pi.single_apply,e] using hw.2.2 _ hj

theorem unshift (hw : Weight D m s A (n+D) w) (hi : i ∈ s) (ha : i ∉ A)
    (h : ¬ Small D m i (w i)) : Weight D m s A n (w-Pi.single i (D:ℝ)) := by
  refine ⟨hw.1.unshift hi h,?_,?_⟩
  · simp [sum_sub_distrib,hw.2.1,Pi.single_apply]
  · intro j hj
    have e : j ≠ i := fun e => ha (e ▸ hj)
    simpa [Pi.single_apply,e] using hw.2.2 _ hj

theorem bary_shift : bary V (w+Pi.single i (D:ℝ)) = bary V w + (D:ℝ) • V i := by
  simp [bary,add_smul,sum_add_distrib,Pi.single_apply,ite_smul]

theorem bary_unshift : bary V (w-Pi.single i (D:ℝ)) = bary V w - (D:ℝ) • V i := by
  simp [bary,sub_smul,sum_sub_distrib,Pi.single_apply,ite_smul]

theorem cell_decomp (hV : Grid ((D:ℝ) • V i)) (hi : i ∈ s) (ha : i ∉ A) :
    Cell D V m s A (n+D) =
      (· + (D:ℝ) • V i) '' (Cell D V m s A n) ∪ Cell D V m s (insert i A) (n+D) := by
  ext x
  constructor
  · rintro ⟨hx,w,hw,e⟩
    by_cases h : Small D m i (w i)
    · exact .inr ⟨hx,w,⟨hw.1,hw.2.1,by simpa using And.intro h hw.2.2⟩,e⟩
    · exact .inl ⟨x - (D:ℝ) • V i,⟨hx.sub hV,w-Pi.single i (D:ℝ),unshift hw hi ha h,by rw [bary_unshift,e]⟩,
        sub_add_cancel _ _⟩
  · rintro (⟨y,⟨hy,w,hw,e⟩,rfl⟩|⟨hx,w,hw,e⟩)
    · exact ⟨hy.add hV,w+Pi.single i (D:ℝ),shift hw hi ha,by rw [bary_shift,e]⟩
    · exact ⟨hx,w,⟨hw.1,hw.2.1,fun j hj => hw.2.2 _ (mem_insert_of_mem hj)⟩,e⟩

theorem cell_disj (hg : Good V s) (hi : i ∈ s) (ha : i ∉ A) :
    Disjoint ((· + (D:ℝ) • V i) '' (Cell D V m s A n)) (Cell D V m s (insert i A) (n+D)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y,⟨_,w,hw,e⟩,rfl⟩ ⟨_,v,hv,he⟩
  have h := shift hw hi ha
  have ee : v = w + Pi.single i (D:ℝ) :=
    hg.unique hg h.1 hv.1 (hv.2.1.trans h.2.1.symm) (by rw [bary_shift,e,he])
  subst v
  exact (hw.1.shift hi).2 (hv.2.2 i (mem_insert_self _ _))

omit [LinearOrder J] in
theorem cell_empty (hm : m ∈ s) (hs : s ⊆ A) (hn : s.card*D ≤ n) : Cell D V m s A n = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨_,w,hw,_⟩
  have he : ∑ i ∈ s, w i = (n:ℝ) := by
    rw [←hw.2.1]
    exact sum_subset (subset_univ _) fun i _ hi =>
      le_antisymm (le_of_not_gt fun t => hi ((hw.1.2 i).mpr (.inr t))) (hw.1.1 i)
  have hd : ∑ i ∈ s, w i < ∑ _i ∈ s, (D:ℝ) :=
    sum_lt_sum (fun i hi => (hw.2.2 _ (hs hi)).1) ⟨m,hm,(hw.2.2 m (hs hm)).2 rfl⟩
  rw [he,sum_const,nsmul_eq_mul] at hd
  exact hd.not_ge (by exact_mod_cast hn)

omit [LinearOrder J] in
theorem cell_sub (m : J) (s A : Finset J) (V : J → ι → ℝ) (n : ℕ) :
    Cell D V m s A n ⊆ points (convexHull ℝ (Set.range V)) n := by
  rintro _ ⟨hg,w,hw,rfl⟩
  refine ⟨hg,?_⟩
  by_cases hn : n=0
  · subst n
    have e : w = 0 := by
      ext i
      exact le_antisymm ((single_le_sum (f:=w) (fun j _ => hw.1.1 j) (mem_univ i)).trans
        (by simp [hw.2.1])) (hw.1.1 i)
    exact ⟨V m,subset_convexHull _ _ (Set.mem_range_self _),by simp [bary,e]⟩
  have h : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨(n:ℝ)⁻¹ • bary V w,?_,smul_inv_smul₀ h _⟩
  exact mem_convexHull_of_exists_fintype (fun i => (n:ℝ)⁻¹ * w i) V
    (fun i => mul_nonneg (by positivity) (hw.1.1 i)) (by rw [← mul_sum,hw.2.1,inv_mul_cancel₀ h])
    (fun i => Set.mem_range_self _) (by simp only [bary,mul_smul,smul_sum])

variable [Fintype ι]

omit [LinearOrder J] in
theorem cell_finite (m : J) (s A : Finset J) (V : J → ι → ℝ) (n : ℕ) :
    (Cell D V m s A n).Finite :=
  (finite_points ((Set.finite_range V).isCompact_convexHull ℝ) n).subset (cell_sub m s A V n)

theorem cell_poly (r : ℕ) (hg : Good V s) (hm : m ∈ s) (hV : ∀ i, Grid ((D:ℝ) • V i)) (A : Finset J) :
    IsPolynomial (fun n => ((Cell D V m s A ((n+A.card)*D+r)).ncard:ℚ)) := by
  by_cases h : s ⊆ A
  · have hs := card_le_card h
    have e : ∀ n : ℕ, Cell D V m s A ((n+A.card)*D+r) = ∅ := fun n => cell_empty hm h ((Nat.mul_le_mul_right _ (hs.trans (Nat.le_add_left _ _))).trans (Nat.le_add_right _ _))
    simp only [e,Set.ncard_empty,Nat.cast_zero]
    exact IsPolynomial.const _
  obtain ⟨i,hi,ha⟩ := not_subset.mp h
  have h' := cell_poly r hg hm hV (insert i A)
  refine IsPolynomial.of_delta ?_ h'
  intro n
  rw [card_insert_of_notMem ha,show (n+1+A.card)*D+r = ((n+A.card)*D+r)+D by ring,
    cell_decomp (hV i) hi ha,Set.ncard_union_eq (cell_disj hg hi ha)
      ((cell_finite _ _ _ _ _).image _) (cell_finite _ _ _ _ _),
    Set.ncard_image_of_injective _ (fun _ _ he => add_right_cancel he),Nat.cast_add, show (n+(A.card+1))*D+r = (n+A.card)*D+r+D by ring]
termination_by Fintype.card J - A.card
decreasing_by
  rw [card_insert_of_notMem ha]
  have hlt : A.card < Fintype.card J := card_lt_univ_of_notMem ha
  omega

end EhrhartCaps.Pull
