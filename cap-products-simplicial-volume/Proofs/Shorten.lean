module

public import Proofs.Graded

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {R : Type v} [CommRing R] {m n d : ℕ}

theorem mem_homology_cycle (A : X.Subcomplex) (c : Chains R X m) (α : homology R A m)
    (h : (relations R A m).mkQ c = α.val) : RelativeCycle A c := by
  have he := h.trans (represents A α).2.symm
  have hm := relations_le R A m ((Submodule.Quotient.eq _).mp he)
  have hc := (cycles R A m).add_mem hm ((mem_cycles _ _).mpr (represents A α).1)
  rw [← mem_cycles]
  rwa [sub_add_cancel] at hc

/-- Every constant cochain in strictly positive even degree is exact. -/
theorem constant_exact (X : SSet.{u}) (d : ℕ) (hd : 0 < d) (he : d % 2 = 0) (t : R) :
    (fun _ : X _⦋d⦌ => t) ∈ exacts R X d := by
  cases d with
  | zero => omega
  | succ n =>
    refine ⟨fun _ => t, ?_⟩
    funext x
    unfold δ
    rw [← sum_smul, show n+2 = 2*((n+1)/2)+1 by omega, alt_sum_odd, one_smul]

theorem subtract_constant (A : X.Subcomplex) (c : Chains R X m) (hc : RelativeCycle A c)
    (d : ℕ) (hd : 0 < d) (he : d % 2 = 0) (h : d ≤ m) (a : cocycles R X d) (t : R) :
    ∃ b : cocycles R X d, cap A c d b = cap A c d a ∧ ∀ x, b.val x = a.val x - t := by
  let k : cocycles R X d := ⟨_, exacts_le R X d (constant_exact X d hd he t)⟩
  have hk : k ∈ coboundaries R X d := constant_exact X d hd he t
  refine ⟨a-k, ?_, fun _ => rfl⟩
  rw [map_sub, LinearMap.mem_ker.mp (cap_kills_exacts A c hc d h hk), sub_zero]

/-- At most one surviving simplex per nonzero evaluation. Identical back
faces and zero divisors can only decrease this number. -/
theorem cap_support (A : X.Subcomplex) (c : Chains R X m) (a : cocycles R X d)
    (β : homology R A (m-d)) (h : cap A c d a = β.val)
    (s : Finset (↥c.support))
    (hs : ∀ j : c.support, a.val (front d j.val) ≠ 0 → j ∈ s) :
    volume A β ≤ s.card := by
  classical
  let z := ∑ j : c.support, (c j * a.val (front d j.val)) •
    (Finsupp.single (back (m-d) j.val) (1:R))
  have hz : (relations R A (m-d)).mkQ z = β.val := by
    refine Eq.trans ?_ h
    unfold z
    rw [map_sum]
    exact sum_congr rfl fun j _ => map_smul _ _ _
  have sub : z.support ⊆ s.image (fun j => back (m-d) j.val) := by
    intro x hx
    by_contra ht
    apply Finsupp.mem_support_iff.mp hx
    unfold z
    rw [Finsupp.finsetSum_apply]
    apply sum_eq_zero
    intro j _
    by_cases hj : a.val (front d j.val) = 0
    · simp [hj]
    have hn : back (m-d) j.val ≠ x := fun he => ht (mem_image.mpr ⟨j, hs j hj, he⟩)
    simp [Finsupp.single_eq_of_ne hn.symm]
  refine le_trans (Nat.sInf_le ⟨z, mem_homology_cycle A z β hz, hz, rfl⟩) ?_
  exact (card_le_card (filter_subset _ _)).trans ((card_le_card sub).trans card_image_le)

theorem one_factor [Fintype R] (A : X.Subcomplex) (α : homology R A m)
    (d : ℕ) (hd : 0 < d) (he : d % 2 = 0) (h : d ≤ m) (a : cocycles R X d)
    (β : homology R A (m-d)) (hb : cap A (representative A α) d a = β.val) :
    Fintype.card R * volume A β ≤ (Fintype.card R - 1) * volume A α := by
  classical
  obtain ⟨c, hc, hh, hv⟩ := reduced A α
  rw [← cap_congr A c _ (hh.trans (represents A α).2.symm) d h] at hb
  let f := fun j : c.support => a.val (front d j.val)
  have ht (t : R) : volume A β ≤ ∑ j : c.support, (if f j ≠ t then 1 else 0 : ℕ) := by
    obtain ⟨b, hb', heval⟩ := subtract_constant A c hc d hd he h a t
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    refine cap_support A c b β (hb'.trans hb) _ ?_
    intro j hj
    rw [heval, sub_ne_zero] at hj
    exact mem_filter.mpr ⟨mem_univ _, hj⟩
  have hs := sum_le_sum (s := univ) (fun t _ => ht t)
  rw [sum_comm, sum_const, card_univ, smul_eq_mul] at hs
  refine le_trans hs ?_
  have hcard (j : c.support) : (∑ t : R, (if f j ≠ t then 1 else 0 : ℕ)) = Fintype.card R - 1 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have hi : univ.filter (fun t => f j ≠ t) = univ.erase (f j) := by
      ext t
      simp [ne_comm]
    rw [hi, card_erase_of_mem (mem_univ _), card_univ]
  rw [sum_const_nat (fun j _ => hcard j), card_univ, Fintype.card_coe, hv, Nat.mul_comm]

theorem path_bound [Fintype R] (A : X.Subcomplex) (s : ℕ) (α : homology R A m)
    (γ : homology R A n) (p : CapPath R A s α γ) :
    Fintype.card R ^ s * volume A γ ≤ (Fintype.card R - 1) ^ s * volume A α := by
  induction p with
  | nil => simp
  | @cons s m n d α β γ hd he h a hb _ ih =>
    let q := Fintype.card R
    rw [pow_succ', mul_assoc]
    refine le_trans (Nat.mul_le_mul_left q ih) ?_
    rw [← mul_assoc, mul_comm q, mul_assoc, pow_succ (q-1), mul_assoc]
    exact Nat.mul_le_mul_left _ (one_factor A α d hd he h a β hb)

theorem volume_pos (A : X.Subcomplex) (γ : homology R A n) (hγ : γ ≠ 0) :
    0 < volume A γ := by
  obtain ⟨c, _, h, hv⟩ := reduced A γ
  rw [← hv, card_pos]
  by_contra ht
  have hc : c = 0 := by
    ext x
    exact not_not.mp (fun h => ht ⟨x, Finsupp.mem_support_iff.mpr h⟩)
  apply hγ
  exact Subtype.ext (h.symm.trans (hc ▸ map_zero _))

end
end CapVolume
