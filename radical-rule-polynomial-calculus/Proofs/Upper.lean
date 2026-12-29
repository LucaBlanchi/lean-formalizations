module
public import Proofs.Frob

@[expose] public section
noncomputable section
namespace RadicalPC
open MvPolynomial
variable {σ K : Type} [Field K] {F : Set (MvPolynomial σ K)}
variable {r : Bool} {D : ℕ} {P Q : MvPolynomial σ K}

theorem raise_power {k n : ℕ} (h : Derives F r D (P ^ k))
    (hkn : k ≤ n) (hd : n * P.totalDegree ≤ D) : Derives F r D (P ^ n) := by
  induction n, hkn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [Nat.succ_mul] at hd
    rw [pow_succ]
    exact (ih (by omega)).times P ((Nat.add_le_add_right (totalDegree_pow P n) _).trans hd)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem twist_forward (hf : Boolean F) (hd : p * P.totalDegree ≤ D)
    (h : Derives F false D P) : Derives F false D (twist p P) := by
  have e : Derives F false D (P^1) := by simpa
  simpa using (raise_power e (Fact.out : p.Prime).pos hd).sub (frob_relation p hf P hd)

/-- Eliminate a coefficient at a time. This also works over imperfect fields. -/
theorem twist_backward (hf : Boolean F) (P : MvPolynomial σ K) (hd : p * P.totalDegree ≤ D)
    (h : Derives F false D (twist p P)) : Derives F false D P := by
  classical
  by_cases hz : P = 0
  · rw [hz]; exact .zero
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show P.support ≠ ∅ from by simpa)
  have hi' := mem_support_iff.mp hi
  let c := (P.coeff i)^p / P.coeff i
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ hi') hi'
  let Q := twist p P - c • P
  have le : Q.support ⊆ P.support :=
    (support_sub _ _ _).trans (Finset.union_subset (support_map_subset _ _) support_smul)
  have cut : i ∉ Q.support := by
    simp [Q,mem_support_iff,twist,coeff_map,frobenius_def,c,div_mul_cancel₀ _ hi']
  have drop : Q.support.card < P.support.card :=
    Finset.card_lt_card ⟨le,fun hle => cut (hle hi)⟩
  have hQ : Derives F false D (twist p Q) := by
    have e : twist p Q = twist p (twist p P) - c^p • twist p P := by
      unfold Q twist
      simp only [map_sub,← C_mul',map_mul,map_C,frobenius_def]
    rw [e]
    exact (twist_forward p hf ((Nat.mul_le_mul_left p (twist_degree p P)).trans hd) h).sub (h.scale _)
  have q := twist_backward hf Q ((Nat.mul_le_mul_left p (degree_le le)).trans hd) hQ
  have u : Derives F false D (c • P) := by simpa [Q] using h.sub q
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using u.scale c⁻¹
termination_by P.support.card

theorem eliminate_root (hf : Boolean F) (hd : p * P.totalDegree ≤ D)
    (h : Derives F false D (P^2)) : Derives F false D P := by
  apply twist_backward p hf P hd
  simpa using (raise_power h (Fact.out : p.Prime).two_le hd).sub (frob_relation p hf P hd)

theorem simulate (hf : Boolean F) (h : Derives F true D P) :
    Derives F false (max D (p * (D / 2))) P := by
  induction h with
  | input hf hd => exact .input hf (hd.trans (le_max_left ..))
  | zero => exact .zero
  | add _ _ h g => exact h.add g
  | scale c _ h => exact h.scale c
  | var i _ d h => exact h.var i (d.trans (le_max_left ..))
  | root _ premise ih =>
    have d := premise.degree
    rw [deg_square] at d
    exact eliminate_root p hf ((Nat.mul_le_mul_left p (by omega)).trans (le_max_right ..)) ih

end RadicalPC
