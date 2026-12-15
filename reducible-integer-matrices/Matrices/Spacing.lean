module

public import Matrices.Vandermonde
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fin.Rev

@[expose] public section


namespace Matrices

open Matrix Polynomial

private theorem sum_larger_indices (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n.choose 2 := by
  simp only [Fin.card_Ioi]
  calc
    _ = ∑ i : Fin n, i.val := by
      rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin n => i.val)]
      apply Finset.sum_congr rfl
      intro i _
      change n - 1 - i.val = i.rev.val
      simp only [Fin.val_rev]
      omega
    _ = n.choose 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i)]
      rw [Finset.sum_range_id, Nat.choose_two_right]

/-- §5. For distinct integral roots modulo q of a monic polynomial,
the modulus is bounded by the diameter to the number of pairs. -/
theorem modulus_le_diameter_pow
    {m D : ℕ} {q : ℤ} {P : ℤ[X]} (hP : P.Monic) (hm : P.natDegree = m)
    (x : Fin (m + 1) → ℤ) (hinj : Function.Injective x)
    (hx : ∀ i, q ∣ P.eval (x i)) (hD : ∀ i j, (x j - x i).natAbs ≤ D) :
    q.natAbs ≤ D ^ ((m+1).choose 2) := by
  have hd : q ∣ (vandermonde x).det := by
    rw [det_vandermonde]
    exact dvd_vandermonde_of_dvd_eval hP hm x hx
  have hpos := Int.natAbs_pos.mpr (det_vandermonde_ne_zero_iff.mpr hinj)
  refine (Nat.le_of_dvd hpos (Int.natAbs_dvd_natAbs.mpr hd)).trans ?_
  change Int.natAbsHom (vandermonde x).det ≤ _
  rw [det_vandermonde, map_prod, ← sum_larger_indices, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro i _
  rw [map_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod fun j _ => hD i j

/-- §5. Any finite set of solutions in a sufficiently short integer interval
contains at most as many elements as the degree of the polynomial. -/
theorem card_le_degree_of_short_interval
    {m D : ℕ} {q a : ℤ} {P : ℤ[X]} (hP : P.Monic) (hm : P.natDegree = m)
    (s : Finset ℤ) (hs : ∀ x ∈ s, q ∣ P.eval x)
    (hI : ∀ x ∈ s, a ≤ x ∧ x ≤ a + D)
    (hD : D ^ ((m+1).choose 2) < q.natAbs) : s.card ≤ m := by
  by_contra! h
  have hcard : Fintype.card (Fin (m+1)) ≤ Fintype.card s := by simpa using Nat.succ_le_of_lt h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  apply hD.not_ge
  refine modulus_le_diameter_pow hP hm (fun i => (e i).val)
    (Subtype.val_injective.comp e.injective) (fun i => hs _ (e i).property) ?_
  intro i j
  have hi := hI _ (e i).property
  have hj := hI _ (e j).property
  omega

/-- The interval form with an arbitrary composite or prime modulus. -/
theorem card_roots_mod_short_interval
    {m D : ℕ} (a q : ℤ) {P : ℤ[X]} (hP : P.Monic) (hm : P.natDegree = m)
    (hD : D ^ ((m+1).choose 2) < q.natAbs) :
    ((Finset.Icc a (a + D)).filter fun x => q ∣ P.eval x).card ≤ m := by
  apply card_le_degree_of_short_interval (a := a) hP hm _ _ _ hD
  · exact fun _ hx => (Finset.mem_filter.mp hx).2
  · exact fun _ hx => Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1

end Matrices
