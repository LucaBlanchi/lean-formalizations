module

public import Proofs.Grid
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Lexicographically maximal nonnegative decompositions yield a half-open
triangulation with one distinguished vertex, even in dimension zero. -/

@[expose] public section
namespace EhrhartCaps
namespace Pull
open Finset Filter Topology

variable {ι J : Type} [Fintype J] [LinearOrder J]

def Better (d : J → ℝ) : Prop := ∃ i, 0 < d i ∧ ∀ j < i, d j = 0

theorem better_alt (d : J → ℝ) (hd : d ≠ 0) : Better d ∨ Better (-d) := by
  let s := univ.filter (fun i => d i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := s.min' hs
  have hi : d i ≠ 0 := (mem_filter.mp (s.min'_mem hs)).2
  have h : ∀ j < i, d j = 0 := by
    intro j hj
    by_contra he
    exact hj.not_ge (min'_le s j (mem_filter.mpr ⟨mem_univ _,he⟩))
  rcases hi.lt_or_gt with t|t
  · exact .inr ⟨i,neg_pos.mpr t,fun j hj => by simp [h j hj]⟩
  · exact .inl ⟨i,t,h⟩

omit [Fintype J] in
theorem lex_max_aux (s : Finset J) (C : Set (J → ℝ)) (hc : IsCompact C) (hne : C.Nonempty) :
    ∃ w ∈ C, ∀ v ∈ C, ∀ i ∈ s, (∀ j ∈ s, j < i → v j = w j) → v i ≤ w i := by
  induction s using Finset.induction_on_min generalizing C with
  | empty => exact ⟨hne.choose,hne.choose_spec,by simp⟩
  | insert i s hi ih =>
    obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hne (continuous_apply i).continuousOn
    obtain ⟨w,⟨hw,he⟩,h⟩ := ih (C ∩ {v | v i = x i})
      (hc.inter_right (isClosed_eq (continuous_apply i) continuous_const)) ⟨x,hx,rfl⟩
    change w i = x i at he
    refine ⟨w,hw,?_⟩
    intro v hv j hj ht
    rcases mem_insert.mp hj with rfl|hs
    · rw [he]; exact hmax hv
    · exact h v ⟨hv,(ht i (mem_insert_self _ _) (hi j hs)).trans he⟩ j hs
        (fun k hk => ht k (mem_insert_of_mem hk))

theorem lex_max (C : Set (J → ℝ)) (hc : IsCompact C) (hne : C.Nonempty) :
    ∃ w ∈ C, ∀ v ∈ C, ¬ Better (v-w) := by
  obtain ⟨w,hw,h⟩ := lex_max_aux univ C hc hne
  refine ⟨w,hw,?_⟩
  rintro v hv ⟨i,hi,e⟩
  exact hi.not_ge (sub_nonpos.mpr (h v hv i (mem_univ _) fun j _ hj =>
    sub_eq_zero.mp (e j hj)))

def bary (V : J → ι → ℝ) (w : J → ℝ) := ∑ i, w i • V i

def Good (V : J → ι → ℝ) (s : Finset J) : Prop :=
  ∀ d : J → ℝ, ∑ i, d i = 0 → bary V d = 0 → (∀ i ∉ s, 0 ≤ d i) → ¬ Better d

def Active (m : J) (s : Finset J) (w : J → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ i, i ∈ s ↔ (i=m ∨ 0 < w i)

variable {m : J} {s t : Finset J} {w v : J → ℝ} {V : J → ι → ℝ}

theorem Good.maximal (hg : Good V s) (hw : Active m s w) (hv : ∀ i, 0 ≤ v i)
    (ht : ∑ i, v i = ∑ i, w i) (he : bary V v = bary V w) : ¬ Better (v-w) := by
  apply hg
  · simp [sum_sub_distrib,ht]
  · unfold bary at *
    simp [sub_smul,sum_sub_distrib,he]
  · intro i hi
    have h : ¬ 0 < w i := fun x => hi ((hw.2 i).2 (.inr x))
    exact sub_nonneg.mpr (le_trans (le_of_not_gt h) (hv i))

theorem Good.unique (hg : Good V s) (hj : Good V t) (hw : Active m s w) (hv : Active m t v)
    (ht : ∑ i, v i = ∑ i, w i) (he : bary V v = bary V w) : v = w := by
  by_contra h
  rcases better_alt (v-w) (sub_ne_zero.mpr h) with e|e
  · exact hg.maximal hw hv.1 ht he e
  · rw [neg_sub] at e
    exact hj.maximal hv hw.1 ht.symm he.symm e

theorem Good.exists_active (hm : ∀ i, m ≤ i) (V : J → ι → ℝ)
    (n : ℕ) (x : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = (n:ℝ))
    (he : bary V v = x) :
    ∃ s : Finset J, Good V s ∧ m ∈ s ∧
        ∃ w, Active m s w ∧ ∑ i, w i = (n:ℝ) ∧ bary V w = x := by
  let C := {w : J → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = (n:ℝ) ∧ bary V w = x}
  have hc : IsCompact C := by
    refine isCompact_Icc.of_isClosed_subset (s:=Set.Icc (0:J → ℝ) (fun _ => (n:ℝ))) ?_ ?_
    · change IsClosed (Set.Ici 0 ∩ ({w : J → ℝ | ∑ i, w i = (n:ℝ)} ∩
        {w : J → ℝ | bary V w = x}))
      unfold bary
      exact isClosed_Ici.inter ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
    · rintro w ⟨hw,hw',_⟩
      exact ⟨hw,fun i => (single_le_sum (f:=w) (fun j _ => hw j) (mem_univ i)).trans hw'.le⟩
  obtain ⟨w,⟨hw,hw',hw''⟩,hmax⟩ := lex_max C hc ⟨v,hv,ht,he⟩
  let s := univ.filter (fun i => i=m ∨ 0 < w i)
  refine ⟨s,?_,by simp [s],w,⟨hw,by simp [s]⟩,hw',hw''⟩
  intro d hd he' hn hbetter
  have hdm : 0 ≤ d m := by
    obtain ⟨i,hi,h⟩ := hbetter
    rcases (hm i).eq_or_lt with rfl|hlt
    · exact hi.le
    · exact (h m hlt).ge
  have hev : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ w i + u * d i := by
    apply eventually_all.mpr
    intro i
    by_cases h : 0 < w i
    · exact ((show Continuous (fun u : ℝ => w i + u * d i) by fun_prop).continuousWithinAt
        (s:=Set.Ioi 0) (x:=0) |>.eventually (le_mem_nhds (by simpa using h)))
    have hd' : 0 ≤ d i := by
      by_cases heq : i = m
      · exact heq.symm ▸ hdm
      exact hn i (by simp [s,heq,h])
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact add_nonneg (hw i) (mul_nonneg (le_of_lt hu) hd')
  obtain ⟨u,hu,hu'⟩ := (hev.and self_mem_nhdsWithin).exists
  have hu0 : 0 < u := hu'
  have hc' : w + u • d ∈ C := by
    refine ⟨hu,?_,?_⟩
    · simp [sum_add_distrib,hw',←mul_sum,hd]
    · unfold bary at *
      simp [add_smul,mul_smul,sum_add_distrib,←smul_sum,he',hw'']
  apply hmax _ hc'
  rw [add_sub_cancel_left]
  obtain ⟨i,hi,h⟩ := hbetter
  exact ⟨i,mul_pos hu0 hi,fun j hj => by simp [h j hj]⟩
end Pull
end EhrhartCaps
