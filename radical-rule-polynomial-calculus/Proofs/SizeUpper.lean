module
public import Proofs.SizeLower

@[expose] public section
noncomputable section
namespace RadicalPC.Size
open MvPolynomial Finset
variable {m : ℕ} {pcr : Bool} {K : Type} [Field K]

theorem sum_terms {σ I : Type} (s : Finset I) (f : I → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).support.card ≤ n) : (∑ i ∈ s, f i).support.card ≤ s.card * n := by
  classical
  exact (card_le_card support_sum).trans (card_biUnion_le_card_mul s _ n h)

theorem pair_terms (i : Fin m) : (pairSum K pcr i).support.card ≤ m * 2 := by
  unfold pairSum
  apply (sum_terms _ _ 2 ?_).trans (by simp)
  intro j _
  apply (sum_terms _ _ 1 ?_).trans (by simp)
  intro b _
  simp [support_X]

theorem sum_bound (s : Finset (Fin m)) :
    (∑ i ∈ s, pairSum K pcr i).support.card ≤ m * (m * 2) := by
  apply (sum_terms _ _ (m * 2) (fun i _ => pair_terms i)).trans
  exact Nat.mul_le_mul_right _ (by simpa using card_le_univ s)

theorem sq_bound (i : Fin m) : (pairSum K pcr i ^ 2).support.card ≤ m * 2 * (m * 2) := by
  classical
  rw [sq]
  exact (card_le_card (support_mul ..)).trans
    (card_add_le.trans (Nat.mul_le_mul (pair_terms i) (pair_terms i)))

theorem cost_cons {σ : Type} (P : MvPolynomial σ K) (L : List (MvPolynomial σ K)) :
    cost (P :: L) = P.support.card + cost L := by simp [cost]

theorem radical_partial (s : Finset (Fin m)) (hs : s.Nonempty) :
    ∃ L, Valid (inputs K m pcr) true L ∧ (∑ i ∈ s, pairSum K pcr i) ∈ L ∧
      cost L ≤ s.card * (6*m^2 + 2*m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s hi ih =>
    let A := pairSum K pcr i
    have ax : A^2 ∈ inputs K m pcr := .inr (.inr (.inl ⟨i,rfl⟩))
    have ea := pair_terms (K := K) (pcr := pcr) i
    have es := sq_bound (K := K) (pcr := pcr) i
    rw [sum_insert hi,card_insert_of_notMem hi]
    rcases eq_empty_or_nonempty s with he|hn
    · subst s
      refine ⟨[A,A^2],.cons (.root rfl (by simp)) (.cons (.input ax) .nil),by simp [A],?_⟩
      simp [cost,A]
      nlinarith
    obtain ⟨L,hL,hQ,hcost⟩ := ih hn
    let Q := ∑ j ∈ s, pairSum K pcr j
    have hc : Valid (inputs K m pcr) true (A :: A^2 :: L) :=
      .cons (.root rfl (by simp)) (.cons (.input ax) hL)
    have st : Step (inputs K m pcr) true (A :: A^2 :: L) (A + Q) := by
      simpa only [one_smul] using (Step.combine (F := inputs K m pcr) (r := true)
        (L := A :: A^2 :: L) (1:K) 1 (List.mem_cons_self (a := A))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ)))
    refine ⟨_,.cons st hc,List.mem_cons_self,?_⟩
    have et := sum_bound (K := K) (pcr := pcr) (insert i s)
    rw [sum_insert hi] at et
    simp only [cost_cons,A,Q]
    nlinarith

theorem radical_short (hm : 1 ≤ m) :
    ∃ L, Valid (inputs K m pcr) true L ∧ (1 : MvPolynomial (Var m pcr) K) ∈ L ∧
      cost L ≤ 6*m^3 + 4*m^2 + 2 := by
  classical
  obtain ⟨L,hL,hQ,hcost⟩ := radical_partial (K := K) (pcr := pcr) (univ : Finset (Fin m))
    ⟨⟨0,hm⟩,mem_univ _⟩
  let Q := ∑ j : Fin m, pairSum K pcr j
  have hc : Valid (inputs K m pcr) true ((Q - 1) :: L) :=
    .cons (.input (.inr (.inr (.inr rfl)))) hL
  have st : Step (inputs K m pcr) true ((Q - 1) :: L) 1 := by
    have e := Step.combine (F := inputs K m pcr) (r := true) (L := (Q - 1) :: L)
      (1:K) (-1) (List.mem_cons_of_mem _ hQ) List.mem_cons_self
    simpa [Q] using e
  refine ⟨_,.cons st hc,List.mem_cons_self,?_⟩
  have ht : (Q - 1).support.card ≤ m * (m * 2) + 1 := by
    apply (card_le_card (support_sub _ Q 1)).trans
    exact (card_union_le ..).trans (Nat.add_le_add (sum_bound univ) (by simp))
  rw [cost_cons,cost_cons,support_one,card_singleton]
  rw [card_univ,Fintype.card_fin] at hcost
  nlinarith

end RadicalPC.Size
