module
public import Proofs.Trace

@[expose] public section
noncomputable section
namespace RadicalPC.Size
open MvPolynomial Finset
variable {σ K : Type} [Field K] {F : Set (MvPolynomial σ K)}
variable {P Q : MvPolynomial σ K} {L : List (MvPolynomial σ K)} {n D : ℕ}

def expense (P : MvPolynomial σ K) := P.support.card * (P.totalDegree + P.support.card)

theorem product_card (Q P : MvPolynomial σ K) :
    (Q * P).support.card ≤ Q.support.card * P.support.card := by
  classical
  exact (card_le_card (support_mul ..)).trans card_add_le

theorem supp_add {a : σ →₀ ℕ} {b : K} (ha : a ∉ P.coeff.support) (hb : b ≠ 0) :
    (monomial a b + P).support.card = P.support.card + 1 := by
  classical
  change a ∉ P.support at ha
  have he : P.coeff a = 0 := not_not.mp (mt mem_support_iff.mpr ha)
  have heq : (monomial a b + P).support = insert a P.support := by
    ext i
    by_cases h : a = i
    · subst i; simp [mem_support_iff,he,hb]
    simp [mem_support_iff,coeff_monomial,h,Ne.symm h]
  rw [heq,card_insert_of_notMem ha]

theorem support_pos (h : P ≠ 0) : 0 < P.support.card :=
  card_pos.mpr (nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h))

theorem card_expense (P : MvPolynomial σ K) : P.support.card ≤ expense P := by
  by_cases hp : P = 0
  · simp [hp,expense]
  have hh := support_pos hp
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem expense_add {a : σ →₀ ℕ} {b : K} (ha : a ∉ P.coeff.support) (hb : b ≠ 0)
    (hp : P ≠ 0) :
    expense P + expense (monomial a b) + (monomial a b + P).support.card ≤
      expense (monomial a b + P) := by
  classical
  obtain ⟨hl,hr⟩ := max_le_iff.mp (split_degree ha hb)
  simp only [expense,supp_add ha hb,support_monomial,hb,↓reduceIte,card_singleton]
  nlinarith [support_pos hp]

theorem extend_mul (h : Valid F false L) (hq : Q ∈ L) (P : MvPolynomial σ K) :
    ∃ T, Valid F false T ∧ L ⊆ T ∧ Q * P ∈ T ∧
      cost T ≤ cost L + Q.support.card * expense P := by
  induction P using MvPolynomial.induction_on'' generalizing L with
  | C a =>
    have st : Step F false L (Q * C a) := by
      rw [mul_comm,C_mul']
      exact .linear (Submodule.smul_mem _ _ (Submodule.subset_span hq))
    refine ⟨_,.cons st h,List.subset_cons_of_subset _ (List.Subset.refl _),List.mem_cons_self,?_⟩
    rw [cost_cons,add_comm]
    apply Nat.add_le_add_left
    exact (product_card ..).trans (Nat.mul_le_mul_left _ (by exact card_expense _))
  | monomial_add a b P ha hb ih im =>
    by_cases hp : P = 0
    · rw [hp,add_zero]; exact im h hq
    obtain ⟨T,ht,hs,hm,hc⟩ := im h hq
    obtain ⟨U,hu,hsub,hp',hc'⟩ := ih ht (hs hq)
    have st : Step F false U (Q * (monomial a b + P)) := by
      rw [mul_add]
      simpa only [one_smul] using (Step.combine (F := F) (r := false) (L := U)
        (1:K) 1 (hsub hm) hp')
    refine ⟨_,.cons st hu,List.subset_cons_of_subset _ (fun _ e => hsub (hs e)),List.mem_cons_self,?_⟩
    rw [cost_cons]
    have e := Nat.mul_le_mul_left Q.support.card (expense_add ha hb hp)
    rw [mul_add,mul_add] at e
    have u := product_card Q (monomial a b + P)
    omega
  | mul_X P i ih =>
    by_cases hp : P = 0
    · simpa [hp] using ih h hq
    obtain ⟨T,ht,hs,hm,hc⟩ := ih h hq
    rw [← mul_assoc]
    refine ⟨_,.cons (.var i hm) ht,List.subset_cons_of_subset _ hs,List.mem_cons_self,?_⟩
    have e : expense (P * X i) = expense P + P.support.card := by
      rw [expense,expense,support_mul_X,card_map,totalDegree_mul_of_isDomain hp (X_ne_zero _),
        totalDegree_X]
      ring
    rw [cost_cons,support_mul_X,card_map,e,mul_add]
    have u := product_card Q P
    omega

end RadicalPC.Size
