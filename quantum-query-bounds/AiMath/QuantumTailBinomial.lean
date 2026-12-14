module

public import AiMath.QuantumProbabilitySigns
public import OdlyzkoPoonen.Probability.BernoulliCount

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators Classical

theorem tailProbability_fintype_congr {α : Type*} (I J : Fintype α) (E : α → Prop) :
    @uniformProbability α I E = @uniformProbability α J E := by
  have h : I=J := Subsingleton.elim I J
  cases h
  rfl

theorem tailAverage_fintype_congr {α : Type*} (I J : Fintype α) (f : α → ℝ) :
    @uniformAverage α I f = @uniformAverage α J f := by
  have h : I=J := Subsingleton.elim I J
  cases h
  rfl

/-- Exact conversion between the Hamming count and the real sign sum. -/
theorem fairSignSum_eq_trueBitCount {n : ℕ} (w : Fin n → Bool) :
    fairSignSum w = (n:ℝ)-2*(trueBitCount w:ℝ) := by
  have hi (i : Fin n) : fairSign (w i) = 1-2*(if w i=true then (1:ℝ) else 0) := by
    cases w i <;> norm_num
  unfold fairSignSum
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hc : (∑ i : Fin n, if w i=true then (1:ℝ) else 0) = (trueBitCount w:ℝ) := by
    simp [trueBitCount]
  rw [hc]
  simp

/-- The fair binomial upper tail defined on its full independent-bit space. -/
noncomputable def binomialTail (n q : ℕ) : ℝ :=
  uniformProbability (fun w : Fin n → Bool => q<trueBitCount w)

/-- Exact probability of a disjoint union of finite events. -/
theorem quantum_unique_union {α β : Type*} [Fintype α] [Fintype β]
    (E : β → α → Prop) (hunique : ∀ a i j, E i a → E j a → i=j) :
    uniformProbability (fun a => ∃ i,E i a)=∑ i,uniformProbability (E i) := by
  simp_rw [uniformProbability_eq_average_indicator]
  rw [← uniformAverage_sum]
  congr 1
  funext a
  by_cases hex : ∃ i,E i a
  · obtain ⟨i,hi⟩ := hex
    rw [if_pos (show ∃ i,E i a from ⟨i,hi⟩)]
    have he (j : β) : E j a ↔ j=i :=
      ⟨fun hj => hunique a j i hj hi,fun hj => by simpa only [hj] using hi⟩
    simp_rw [he]
    simp
  · rw [if_neg hex]
    symm
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun hi => hex ⟨i,hi⟩)

/-- The probability definition is exactly the finite binomial sum. -/
theorem binomialTail_eq_sum (n q : ℕ) :
    binomialTail n q = ∑ k : Fin (n+1),
      if q<k.val then (n.choose k.val:ℝ)/(2:ℝ)^n else 0 := by
  let E := fun (k : Fin (n+1)) (w : Fin n → Bool) => trueBitCount w=k.val ∧ q<k.val
  have he : (fun w : Fin n → Bool => q<trueBitCount w) =
      (fun w => ∃ k : Fin (n+1), E k w) := by
    funext w
    apply propext
    constructor
    · intro h
      have hc : trueBitCount w≤n := (Finset.card_filter_le _ _).trans_eq (by simp)
      exact ⟨⟨trueBitCount w,by omega⟩,rfl,h⟩
    · rintro ⟨k,hk,hq⟩
      simpa only [hk] using hq
  unfold binomialTail
  rw [he, quantum_unique_union E (by
    intro w k l hk hl
    apply Fin.ext
    exact hk.1.symm.trans hl.1)]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : q<k.val
  · have hE : E k = (fun w : Fin n → Bool => trueBitCount w=k.val) := by
      funext w
      simp [E,hk]
    rw [hE, uniformProbability_trueBitCount]
    simp [hk]
  · have hE : E k = (fun _ : Fin n → Bool => False) := by funext w; simp [E,hk]
    rw [hE, uniformProbability_false]
    simp [hk]

/-- Hoeffding's upper-tail estimate with the manuscript's query threshold.
This verifies an upper bound; it does not assert a tilted lower estimate. -/
theorem binomialTail_hoeffding {n q : ℕ} (hn : 0<n) (hq : (n:ℝ)/2≤q) :
    binomialTail n q ≤ Real.exp (-2*((q:ℝ)-(n:ℝ)/2)^2/n) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have ht : 0≤2*((q:ℝ)-(n:ℝ)/2) := by linarith
  have h := gaussian_chernoff (fun w : Fin n → Bool => -fairSignSum w) hnR
    (by
      intro u
      simp only [mul_neg]
      have hh := fairSignSum_mgf_bound (ι:=Fin n) (-u)
      simp only [mul_neg, neg_mul, neg_sq, Fintype.card_fin] at hh
      exact (tailAverage_fintype_congr _ _ _).le.trans hh) ht
  unfold binomialTail
  calc
    _ ≤ uniformProbability (fun w : Fin n → Bool =>
        2*((q:ℝ)-(n:ℝ)/2)≤-fairSignSum w) := by
      apply uniformProbability_mono
      intro w hw
      rw [fairSignSum_eq_trueBitCount]
      have hwR : (q:ℝ)<trueBitCount w := by exact_mod_cast hw
      linarith
    _ ≤ _ := by
      have he : -(2*((q:ℝ)-(n:ℝ)/2))^2/(2*n) =
          -2*((q:ℝ)-(n:ℝ)/2)^2/n := by field_simp <;> ring
      rw [he] at h
      exact (tailProbability_fintype_congr _ _ _).le.trans h

#print axioms binomialTail_hoeffding
end AiMath.Quantum
