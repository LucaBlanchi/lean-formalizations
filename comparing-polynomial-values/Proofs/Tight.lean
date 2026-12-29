module

public import Proofs.Resonance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compactness at the second scale of a finite family of register values. -/
@[expose] public noncomputable section
namespace AMC
open Filter Set Topology

variable {B : ℕ}

lemma threshold (v : ℕ → Fin B → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, ∃ᶠ n in atTop, ∀ t, v n t ≤ L → v n t ≤ M := by
  classical
  let P (s : Finset (Fin B)) := ∃ M : ℝ, 0 < M ∧ ∃ᶠ n in atTop, ∀ t ∈ s, v n t ≤ M
  let A := Finset.univ.filter P
  have ne : A.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    1,one_pos,(Eventually.of_forall (by simp)).frequently⟩⟩
  obtain ⟨s,hs,maximal⟩ := Finset.exists_maximal ne
  obtain ⟨M,hM,freq⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨M,hM,fun L => ?_⟩
  have h : ∀ᶠ n in atTop, ∀ t, (∀ j ∈ s, v n j ≤ M) → v n t ≤ L → t ∈ s := by
    refine eventually_all.mpr fun t => ?_
    by_contra hf
    have hh := not_eventually.mp hf
    have h' : insert t s ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,max M L,lt_max_of_lt_left hM,hh.mono ?_⟩
      intro n hn j hj
      push Not at hn
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact hn.2.1.trans (le_max_right _ _)
      exact (hn.1 _ mem).trans (le_max_left _ _)
    have mem : t ∈ s := maximal h' (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
    exact hf (Eventually.of_forall fun _ _ _ => mem)
  exact (freq.and_eventually h).mono fun n hn t ht => hn.1 _ (hn.2 _ hn.1 ht)

lemma offset_limit (w : Fin B → ℝ) :
    ∃ J : ℕ, ∀ t u v, ∀ p q : ℕ, w t ≠ 0 → w u ≠ 0 →
      w t = w u/2^p + w v/2^q → p ≤ J := by
  have ev : ∀ᶠ p : ℕ in atTop, ∀ t u v, ∀ q : ℕ, w t ≠ 0 → w t = w u/2^p + w v/2^q → w u = 0 := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    have ht := (tendsto_const_nhds (x:=w t)).sub
      (vanishing (tendsto_const_nhds (x:=w u)) (tendsto_id (α:=ℕ) (x:=atTop)))
    filter_upwards [one_operand ht (tendsto_const_nhds (x:=w v))] with p h q hn e
    rcases h q (sub_eq_iff_eq_add'.mpr e) with eh|⟨_,eh⟩
    · simp only [sub_zero] at eh
      have hh : w u / (2:ℝ)^p = 0 := by linarith
      exact (div_eq_zero_iff.mp hh).resolve_right (by positivity)
    exact (hn (by simpa using eh)).elim
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ev
  exact ⟨J,fun t u v p q ht hn e => le_of_not_gt fun h => hn (hJ p h.le t u v q ht e)⟩

end AMC
