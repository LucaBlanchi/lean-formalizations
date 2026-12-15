module

public import Matrices.JointGalois
public import Matrices.TupleResidue
public import Matrices.ResidueSieve
public import Mathlib.Data.Fintype.Perm

@[expose] public section


open Matrix Finset
namespace Matrices

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] {k : I → ℕ}

theorem tuple_box_sieve (q : ι → ℕ) (hp : ∀ j, (q j).Prime)
    (hq : ∀ j, 2 * (∑ i, k i) ^ 2 ≤ q j) (hc : Pairwise fun i j => (q i).Coprime (q j))
    (s : Finset (∀ i, Matrix (Fin (k i)) (Fin (k i)) ℤ))
    (R : ∀ i, Fin (k i) → Fin (k i) → ℝ)
    (hR : ∀ i j l, ((∏ j, q j : ℕ) : ℝ) ≤ R i j l)
    (hs : ∀ A ∈ s, ∀ i j l, |(A i j l : ℝ)| ≤ R i j l)
    (ha : ∀ A ∈ s, ¬ FullJointGalois k (fun i => (A i).charpoly)) :
    (s.card : ℝ) ≤ ((∏ i, (k i).factorial : ℕ) : ℝ) *
      (tupleDelta k ^ Fintype.card ι * 3 ^ (∑ i, k i ^ 2) * ∏ i, ∏ j, ∏ l, R i j l) := by
  classical
  have hp' (j : ι) : Fact (q j).Prime := ⟨hp j⟩
  let G := ∀ i, Equiv.Perm (Fin (k i))
  let E := tupleEquiv k ℤ
  let t (σ : G) := s.filter (fun A => ∀ j, ¬ FrobeniusTuple σ
    (fun i => (A i).map (Int.castRingHom (ZMod (q j)))))
  have hsub : s ⊆ univ.biUnion t := by
    intro A hA
    by_contra hn
    apply ha A hA
    apply full_joint_galois_of_frobenius
    intro σ
    have hu : A ∉ t σ := fun h => hn (mem_biUnion.mpr ⟨σ,mem_univ _,h⟩)
    simp only [t, mem_filter, hA, true_and, not_forall, not_not] at hu
    obtain ⟨j,hj⟩ := hu
    exact ⟨q j,hp' j,hj⟩
  let r : TupleCoord k → Unit → ℝ := fun z _ => R z.1 z.2.1 z.2.2
  have hr : (∏ i, ∏ j, r i j) = ∏ i, ∏ j, ∏ l, R i j l := by
    simp [r, TupleCoord, Fintype.prod_sigma, Fintype.prod_prod_type]
  have hn : Fintype.card (TupleCoord k) * Fintype.card Unit = ∑ i, k i ^ 2 := by
    simp [TupleCoord, pow_two]
  have hG : Fintype.card G = ∏ i, (k i).factorial := by
    simp [G, Fintype.card_pi, Fintype.card_perm]
  have hb (σ : G) : ((t σ).card : ℝ) ≤
      tupleDelta k ^ Fintype.card ι * 3 ^ (∑ i, k i ^ 2) * ∏ i, ∏ j, ∏ l, R i j l := by
    have HH := residue_box_sieve q (fun j => (hp j).ne_zero) hc (fun j => tupleBad σ (q j))
      (fun j => tupleBad_density σ (hq j)) ((t σ).map E.toEmbedding) r
      (fun z _ => hR _ _ _) (by
        intro x hx z _
        obtain ⟨A,hA,rfl⟩ := mem_map.mp hx
        exact hs A (mem_filter.mp hA).1 z.1 z.2.1 z.2.2) (by
        intro x hx j
        obtain ⟨A,hA,rfl⟩ := mem_map.mp hx
        exact (mem_tupleBad_iff σ _).mpr ((mem_filter.mp hA).2 j))
    rwa [card_map, hn, hr] at HH
  have h0 := (card_le_card hsub).trans card_biUnion_le
  have h1 : (s.card : ℝ) ≤ ∑ σ, ((t σ).card : ℝ) := by exact_mod_cast h0
  exact h1.trans ((sum_le_sum (fun σ _ => hb σ)).trans_eq (by
    rw [sum_const, nsmul_eq_mul, card_univ, hG]))

end Matrices

