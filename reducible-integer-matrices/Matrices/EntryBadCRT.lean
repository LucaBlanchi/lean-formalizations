module

public import Matrices.EntryDiagonalResidue

@[expose] public section


namespace Matrices
open Matrix Real Finset

variable {r : ℕ} (m : Fin r → ℕ)

set_option maxHeartbeats 800000 in
theorem entry_bad_crt {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    (hp : ∀ j, (q j).Prime) (hq : ∀ j, 2 * (∑ i, m i) ^ 2 ≤ q j)
    (hc : Pairwise fun i j => (q i).Coprime (q j)) :
    ∃ B : Finset (Matrix (FlagEntry (flagLevel m)) Unit (ZMod (∏ j,q j))),
      (B.card : ℝ) / (∏ j,q j : ℕ) ^ Fintype.card (FlagEntry (flagLevel m)) ≤
        ((∏ i,(m i).factorial : ℕ) : ℝ) * tupleDelta m ^ Fintype.card ι ∧
      ∀ v, ¬ FullJointGalois m (fun i => (entryDiagonal m v i).charpoly) →
        (entryColumn v).map (Int.castRingHom (ZMod (∏ j,q j))) ∈ B := by
  classical
  have hp' (j : ι) : Fact (q j).Prime := ⟨hp j⟩
  have hn (j : ι) : q j ≠ 0 := (hp j).ne_zero
  let Q := ∏ j,q j
  have hQ : 0 < Q := prod_pos fun j _ => (hp j).pos
  let : NeZero Q := ⟨hQ.ne'⟩
  let G := ∀ i, Equiv.Perm (Fin (m i))
  let t (σ : G) : Finset (Matrix (FlagEntry (flagLevel m)) Unit (ZMod Q)) :=
    univ.filter (fun A => ∀ j,matrixCRTEquiv q hn hc A j ∈ entryBad m σ (q j))
  refine ⟨univ.biUnion t,?_,?_⟩
  · have hb (σ : G) : ((t σ).card : ℝ) / (Q : ℝ) ^ Fintype.card (FlagEntry (flagLevel m))
        ≤ tupleDelta m ^ Fintype.card ι := by
      have hh := allowedMatrixCRT_density q hn hc (fun j => entryBad m σ (q j))
        (fun j => entryBad_density m σ (hq j))
      rw [Fintype.card_unit,Nat.mul_one,Nat.card_eq_fintype_card] at hh
      rw [Fintype.card_subtype] at hh
      exact hh
    have hu : ((univ.biUnion t).card : ℝ) ≤ ∑ σ, ((t σ).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hG : Fintype.card G = ∏ i,(m i).factorial := by
      simp [G,Fintype.card_pi,Fintype.card_perm]
    refine le_trans (div_le_div_of_nonneg_right hu (by positivity)) ?_
    rw [Finset.sum_div]
    exact (sum_le_sum (fun σ _ => hb σ)).trans_eq (by
      rw [sum_const,nsmul_eq_mul,card_univ,hG])
  · intro v hv
    by_contra hh
    apply hv
    apply full_joint_galois_of_frobenius
    intro σ
    have hbad : (entryColumn v).map (Int.castRingHom (ZMod Q)) ∉ t σ :=
      fun h => hh (mem_biUnion.mpr ⟨σ,mem_univ _,h⟩)
    simp only [t,mem_filter,mem_univ,true_and,not_forall] at hbad
    obtain ⟨j,hj⟩ := hbad
    refine ⟨q j,hp' j,?_⟩
    rw [matrixCRTEquiv_intCast] at hj
    by_contra hu
    apply hj
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [entryDiagonalMap_cast,mem_tupleBad_iff,Equiv.symm_apply_apply]
    exact hu

theorem entry_bad_decay :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : ℝ}, 0 < S → 16 * log (2 * (tuplePrimeThreshold m : ℝ)) ≤ log S →
      ∃ (Q : ℕ) (B : Finset (Matrix (FlagEntry (flagLevel m)) Unit (ZMod Q))),
        0 < Q ∧ (Q : ℝ) ≤ S ^ ((1:ℝ)/4) ∧
        (B.card : ℝ) / (Q : ℝ) ^ Fintype.card (FlagEntry (flagLevel m)) ≤
          ((∏ i,(m i).factorial : ℕ) : ℝ) * exp (-c * sqrt (log S)) ∧
        ∀ v, ¬ FullJointGalois m (fun i => (entryDiagonal m v i).charpoly) →
          (entryColumn v).map (Int.castRingHom (ZMod Q)) ∈ B := by
  classical
  obtain ⟨c,hc,h⟩ := prime_sqrt_decay (tuplePrimeThreshold m) (Nat.succ_pos _)
    (tupleDelta_pos m) (tupleDelta_lt_one m)
  refine ⟨c,hc,fun {S} hS hl => ?_⟩
  obtain ⟨P,hP,hq,hd⟩ := h hS hl
  let q : ↥P → ℕ := Subtype.val
  have hp (j : ↥P) : (q j).Prime := (hP j j.property).1
  have hm (j : ↥P) : 2 * (∑ i, m i) ^ 2 ≤ q j :=
    le_trans (Nat.le_succ _) (hP j j.property).2.le
  have hpair : Pairwise fun i j => (q i).Coprime (q j) :=
    fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr (Subtype.val_injective.ne hij)
  have hprod : ∏ j, q j = ∏ p ∈ P, p := by simpa [q] using Finset.prod_attach P id
  obtain ⟨B,hB,hv⟩ := entry_bad_crt m q hp hm hpair
  refine ⟨_,B,prod_pos (fun j _ => (hp j).pos),by rwa [hprod],?_,hv⟩
  rw [Fintype.card_coe] at hB
  exact hB.trans (mul_le_mul_of_nonneg_left hd (by positivity))

end Matrices
