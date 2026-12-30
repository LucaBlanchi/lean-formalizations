module
public import Proofs.Expansion

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}

theorem power_bound (hl : 16*l ≤ n) :
    n.choose l ^ 16 ≤ n.choose (16*l) * ((16*l).choose l)^16 := by
  let T (s : Finset (Fin n)) := Fintype.piFinset
    (fun _ : Fin 16 => s.powersetCard l)
  have size (s : Finset (Fin n)) : (T s).card = s.card.choose l ^ 16 := by
    simp [T, Fintype.card_piFinset, card_powersetCard]
  let M := (univ : Finset (Fin n)).powersetCard (16*l)
  have hs : T univ ⊆ M.biUnion T := by
    intro f hf
    have hc (i : Fin 16) : (f i).card = l :=
      (mem_powersetCard.mp (Fintype.mem_piFinset.mp hf i)).2
    have hb : (univ.biUnion f).card ≤ 16*l :=
      card_biUnion_le.trans (by simp [hc])
    obtain ⟨s,h,he⟩ := exists_superset_card_eq hb (by simpa using hl)
    exact mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,he⟩,
      Fintype.mem_piFinset.mpr fun i => mem_powersetCard.mpr
        ⟨fun x hx => h (mem_biUnion.mpr ⟨i,mem_univ i,hx⟩),hc i⟩⟩
  have hh := (card_le_card hs).trans card_biUnion_le
  rw [size, card_univ, Fintype.card_fin] at hh
  refine hh.trans ?_
  calc
    _ = ∑ _s ∈ M, (16*l).choose l ^ 16 := sum_congr rfl fun s h => by
      rw [size, (mem_powersetCard.mp h).2]
    _ ≤ n.choose (16*l) * ((16*l).choose l)^16 := by simp [M,card_powersetCard]

theorem grow (h : l ≤ j) (hj : 2*j ≤ n) : n.choose l ≤ n.choose j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem middle (h : 2*j ≤ n) : 2^j ≤ n.choose j := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have h1 := ih (n := n-2) (by omega)
    obtain ⟨m,rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
    simp only [Nat.add_sub_cancel] at h1
    rw [Nat.choose_succ_succ, pow_succ]
    have h3 := Nat.choose_le_succ m j
    have h4 : m.choose j ≤ (m+1).choose (j+1) := by rw [Nat.choose_succ_succ]; omega
    rw [mul_two]
    exact Nat.add_le_add (h1.trans h3) (h1.trans h4)

theorem sparse_power (hl : 256*l ≤ j) (hj : 2*j ≤ n) :
    n.choose l ^ 8 ≤ n.choose j := by
  have ha := grow (l := 16*l) (by omega) hj
  have hb : ((16*l).choose l)^16 ≤ n.choose j := by
    refine le_trans (Nat.pow_le_pow_left (Nat.choose_le_two_pow _ _) _) ?_
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans (middle hj)
  have hc : (n.choose l ^ 8)^2 ≤ (n.choose j)^2 := by
    rw [← pow_mul, sq (n.choose j)]
    exact (power_bound (by omega)).trans (Nat.mul_le_mul ha hb)
  exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge hc

end SoficEntropy.Permutations
