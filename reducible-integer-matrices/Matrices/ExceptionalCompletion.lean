module

public import Matrices.ExceptionalPowerPrefix
public import Matrices.ExceptionalPowerSums

@[expose] public section

namespace Matrices

open Finset

variable {ι K : Type*} [Fintype ι] [Field K] {p : ℕ} [CharP K p] {l r : ℕ}

private theorem exceptional_repeated_power (q : ι → Fin r) (y : Fin r → K) (j : ℕ) :
    ∑ i, y (q i)^j = ∑ t, ((univ.filter fun i => q i = t).card:K) * y t ^ j := by
  rw [← sum_fiberwise univ q]
  refine sum_congr rfl fun t _ => ?_
  have he (i : ι) (hi : i ∈ univ.filter (fun i => q i = t)) :
      y (q i)^j = y t^j := by rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]

theorem exceptional_labeled_completions (hp : Fintype.card ι < p)
    (q : ι → Fin r) (hq : Function.Surjective q) (S : Finset (ι → K))
    (hS : ∀ x ∈ S, ∃ y : Fin r → K, Function.Injective y ∧ x = y ∘ q)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ∀ j ≤ r,
      (exceptionalRootProduct x).coeff (Fintype.card ι-j) =
      (exceptionalRootProduct y).coeff (Fintype.card ι-j)) :
    S.card ≤ (r*r+1)^r := by
  classical
  rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h]
  choose y hy he using fun x : ↥S => hS x x.property
  have hi : Function.Injective y := by
    intro x z hh
    exact Subtype.ext ((he x).trans ((congrArg (fun t => t ∘ q) hh).trans (he z).symm))
  let w (t : Fin r) := ((univ.filter fun i => q i = t).card:K)
  let u (j : Fin r) := ∑ i, a i ^ (j.val+1)
  have hw (t : Fin r) : w t ≠ 0 := by
    obtain ⟨i,hi⟩ := hq t
    unfold w
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
      ((card_le_univ _).trans_lt hp)
  have hr : r ≤ Fintype.card ι := by simpa using Fintype.card_le_of_surjective q hq
  have hn (i : Fin r) : ((i.val+1:ℕ):K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [← Fintype.card_coe, ← card_univ, ← card_image_of_injective _ hi]
  apply exceptional_power_sums w u hw hn
  · intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact hy x
  · intro z hz j
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    have hh := exceptional_power_prefix x.val a r hr (hc x x.property a ha)
      (j.val+1) (by omega) j.isLt
    rw [he x, Function.comp_def, exceptional_repeated_power] at hh
    exact hh

def exceptionalCompletionBound (n : ℕ) : ℕ :=
  ∑ r ∈ range (n+1), r^n * (r*r+1)^r

theorem exceptional_completions (hp : Fintype.card ι < p)
    (S : Finset (ι → K)) (hS : ∀ x ∈ S, Nat.card (Set.range x) ≤ l)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ∀ j ≤ l,
      (exceptionalRootProduct x).coeff (Fintype.card ι-j) =
      (exceptionalRootProduct y).coeff (Fintype.card ι-j)) :
    S.card ≤ exceptionalCompletionBound (Fintype.card ι) := by
  classical
  let T (r : ℕ) (q : ι → Fin r) := S.filter fun x =>
    r ≤ l ∧ Function.Surjective q ∧ ∃ y : Fin r → K, Function.Injective y ∧ x = y ∘ q
  have ht (r : ℕ) (q : ι → Fin r) : (T r q).card ≤ (r*r+1)^r := by
    rcases (T r q).eq_empty_or_nonempty with h|⟨a,ha⟩
    · simp [h]
    obtain ⟨_,hr,hq,_⟩ := mem_filter.mp ha
    exact exceptional_labeled_completions hp q hq _
      (fun _ hx => (mem_filter.mp hx).2.2.2)
      (fun x hx y hy j hj => hc x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 j (hj.trans hr))
  have hs : S ⊆ (range (Fintype.card ι + 1)).biUnion fun r => univ.biUnion (T r) := by
    intro x hx
    let inst : Fintype (Set.range x) := Set.fintypeRange x
    let e := Fintype.equivFin (Set.range x)
    let q := e ∘ Set.rangeFactorization x
    refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (Fintype.card_range_le x)),
      mem_biUnion.mpr ⟨q,mem_univ _,mem_filter.mpr ⟨hx,?_,?_,?_⟩⟩⟩
    · simpa only [Nat.card_eq_fintype_card] using hS x hx
    · exact e.surjective.comp Set.rangeFactorization_surjective
    · exact ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective,
        funext fun i => by simp [q]⟩
  refine (card_le_card hs).trans ((card_biUnion_le).trans (sum_le_sum fun r _ =>
    card_biUnion_le.trans ?_))
  simpa using (sum_le_sum (s := univ) (fun q _ => ht r q))

end Matrices
