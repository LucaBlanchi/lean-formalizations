module
public import Mathlib.Data.Finset.Max
public import Proofs.Distances

@[expose] public section
noncomputable section
namespace Cheeger.Circle
open Finset Classical
variable {θ : ℝ} {n i j : ℕ}

variable {C : Finset ℕ}
theorem distance (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (sub : C ⊆ range n)
    (cl : (rule θ).Clique C) (hi : i ∈ C) (hj : j ∈ C)
    (lt : rank n θ i < rank n θ j) :
    rank n θ j < rank n θ i + ⌈n*θ⌉₊ ∨ rank n θ i+n < rank n θ j+⌈n*θ⌉₊ := by
  have ne : i ≠ j := by rintro rfl; omega
  have l := (either (θ := θ) ne).resolve_right (fun h => lt.asymm (rank_mono (sub hj) h))
  rcases gap (cl _ hi _ hj ne) with h|h
  · exact .inl (within h0 h1 (sub hj) h)
  exact .inr (around h0 h1 (sub hi) l h)

theorem sparse (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (sub : C ⊆ range n)
    (cl : (rule θ).Clique C) (pos : 0 < ⌈n*θ⌉₊) (small : 2*⌈n*θ⌉₊ ≤ n) :
    C.card ≤ ⌈n*θ⌉₊ := by
  let k := ⌈n*θ⌉₊
  by_cases empty : C = ∅
  · simp [empty]
  obtain ⟨a,ha,minimal⟩ := C.exists_min_image (rank n θ) (nonempty_iff_ne_empty.mpr empty)
  let f (z : ℕ) := if z < rank n θ a + k then z - rank n θ a else z + k - n - rank n θ a
  rw [← card_range ⌈n*θ⌉₊]
  refine card_le_card_of_injOn (fun i => f (rank n θ i)) ?_ ?_
  · intro i hi
    have le := minimal i hi
    have b := rank_lt (θ := θ) (sub hi)
    apply mem_range.mpr
    dsimp only [f,k]; split <;> omega
  have ne {i j} (hi : i ∈ C) (hj : j ∈ C) (lt : rank n θ i < rank n θ j) :
      f (rank n θ i) ≠ f (rank n θ j) := by
    have li := minimal i hi
    have lj := minimal j hj
    have e := distance h0 h1 sub cl hi hj lt
    have v := distance h0 h1 sub cl ha hj (li.trans_lt lt)
    by_cases h : rank n θ i = rank n θ a
    · unfold f k; split_ifs <;> omega
    have u := distance h0 h1 sub cl ha hi (by omega)
    unfold f k; split_ifs <;> omega
  intro i hi j hj eq
  rcases lt_trichotomy (rank n θ i) (rank n θ j) with l|e|g
  · exact (ne hi hj l eq).elim
  · exact rank_inj (sub hi) (sub hj) e
  exact (ne hj hi g eq.symm).elim

theorem no_next (half : θ ≤ 1/2) (cl : (rule θ).Clique C)
    (hi : i ∈ C) (hj : j ∈ C) (e : i+1 = j) : False := by
  subst j
  obtain ⟨_,z,h⟩ := cl _ hi _ hj (by omega)
  push_cast at h
  obtain ⟨a,b⟩ := abs_lt.mp h
  rcases le_or_gt z 0 with l|g
  · have : (z:ℝ) ≤ 0 := by exact_mod_cast l
    linarith
  have : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  linarith

theorem clique_bound (h0 : 0 ≤ θ) (half : θ ≤ 1/2) (n : ℕ) (C : Finset ℕ)
    (sub : C ⊆ range n) (cl : (rule θ).Clique C) : (C.card : ℝ) ≤ n * θ + 1 := by
  by_cases z : θ = 0
  · subst θ
    have hc : C.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra e
      obtain ⟨_,x,h⟩ := cl _ hi _ hj e
      exact (abs_nonneg _).not_gt h
    simpa using (show (C.card:ℝ) ≤ 1 by exact_mod_cast hc)
  by_cases zn : n = 0
  · subst n; simp at sub; simp [sub]
  have ht := lt_of_le_of_ne h0 (Ne.symm z)
  have hn := Nat.pos_of_ne_zero zn
  have pos : 0 < n*θ := by positivity
  have he : C.card ≤ ⌈n*θ⌉₊ := by
    by_cases small : 2*⌈n*θ⌉₊ ≤ n
    · exact sparse h0 (by linarith) sub cl (Nat.ceil_pos.mpr pos) small
    rw [← card_range ⌈n*θ⌉₊]
    apply card_le_card_of_injOn (fun i => i/2)
    · intro i hi
      have := mem_range.mp (sub hi)
      apply mem_range.mpr; dsimp; omega
    intro i hi j hj eq
    change i / 2 = j / 2 at eq
    have hne : i + 1 ≠ j := no_next half cl hi hj
    have hen : j + 1 ≠ i := no_next half cl hj hi
    omega
  exact (Nat.cast_le.mpr he).trans (Nat.ceil_lt_add_one pos.le).le

end Cheeger.Circle
