module
public import Proofs.Permutations.Transitive

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

open Equiv
variable {Ω : Type} [Fintype Ω] {V : Type} [Fintype V] {m : ℕ}

def spoiled (f : Ω → Perm V × Perm V) :=
  univ.filter (fun x => f x ∈ failures V)

theorem one_tail (f : Ω → Perm V × Perm V)
    (hu : ∀ p, (univ.filter fun x => f x = p).card * Fintype.card (Perm V)^2 = Fintype.card Ω)
    (hm : m^4 ≤ Fintype.card V) :
    m * (spoiled f).card ≤ 9 * Fintype.card Ω := by
  let k := Fintype.card (Perm V)^2
  have hp : 0 < k := pow_pos (Fintype.card_pos (α := Perm V)) _
  have he : (spoiled f).card * k ≤ (failures V).card * Fintype.card Ω := by
    let T := fun p => univ.filter (fun x => f x = p)
    have h : spoiled f ⊆ (failures V).biUnion T := by
      intro x hx
      exact mem_biUnion.mpr ⟨f x,(mem_filter.mp hx).2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    refine le_trans (Nat.mul_le_mul_right k ((card_le_card h).trans card_biUnion_le)) ?_
    rw [Finset.sum_mul]
    refine le_trans (sum_le_sum (g := fun _ => Fintype.card Ω) ?_) ?_
    · exact fun p _ => (hu p).le
    · simp
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    m * (spoiled f).card * k ≤ m * ((failures V).card * Fintype.card Ω) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left m he
    _ ≤ 9*k * Fintype.card Ω := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (tail hm)
    _ = _ := by ring

variable {I : Type} [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]

theorem select (f : ∀ i, Ω → Perm (U i) × Perm (U i))
    (hu : ∀ i p, (univ.filter fun x => f i x = p).card * Fintype.card (Perm (U i))^2 =
      Fintype.card Ω)
    (hm : ∀ i, (18 * Fintype.card I + 1)^4 ≤ Fintype.card (U i))
    (loss : Ω → ℝ) (hl : ∀ x, 0 ≤ loss x) (δ : ℝ) (hδ : 0 < δ)
    (he : 2 * ∑ x, loss x < δ * Fintype.card Ω) :
    ∃ x, loss x < δ ∧ ∀ i, expands (fun _ => ()) (f i x).1 (f i x).2 256 := by
  let M := univ.biUnion (fun i => spoiled (f i))
  have hM : 2*M.card ≤ Fintype.card Ω := by
    let n := 18 * Fintype.card I + 1
    have hh : n * M.card ≤ Fintype.card I * (9 * Fintype.card Ω) := by
      refine (Nat.mul_le_mul_left n (card_biUnion_le (s := univ)
        (t := fun i => spoiled (f i)))).trans ?_
      rw [Finset.mul_sum]
      exact (sum_le_sum (s := univ) (fun i _ => one_tail _ (hu i) (hm i))).trans (by simp)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by unfold n;omega)
    unfold n at *
    nlinarith
  by_contra! h
  have hh (x : Ω) (hx : x ∈ Mᶜ) : δ ≤ loss x := by
    by_contra! h'
    obtain ⟨i,hi⟩ := h x h'
    exact mem_compl.mp hx (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
      ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩⟩)
  have he' := (sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun x _ _ => hl x))
  rw [sum_const,nsmul_eq_mul] at he'
  have hc : (Fintype.card Ω:ℝ) ≤ 2*((Mᶜ).card:ℝ) := by
    exact_mod_cast (show Fintype.card Ω ≤ 2*(Mᶜ).card by rw [card_compl];omega)
  linarith only [he', he, mul_le_mul_of_nonneg_left hc hδ.le]

end SoficEntropy.Permutations
