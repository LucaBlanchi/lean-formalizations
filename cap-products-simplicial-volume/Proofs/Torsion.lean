module

public import Proofs.Shorten

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {R : Type v} [CommRing R] {m n d : ℕ}

theorem rounding (k a x y z : ℤ) (hk : 0 < k) (h : k*a = x-y+z) :
    a - (x/k - y/k + z/k) = 0 ∨ a - (x/k - y/k + z/k) = 1 := by
  let b := a - (x/k - y/k + z/k)
  have he : k*b = x%k - y%k + z%k := by
    unfold b
    rw [mul_sub, mul_add, mul_sub]
    have := Int.emod_add_mul_ediv x k
    have := Int.emod_add_mul_ediv y k
    have := Int.emod_add_mul_ediv z k
    omega
  have := Int.emod_nonneg x hk.ne'
  have := Int.emod_nonneg y hk.ne'
  have := Int.emod_nonneg z hk.ne'
  have := Int.emod_lt_of_pos x hk
  have := Int.emod_lt_of_pos y hk
  have := Int.emod_lt_of_pos z hk
  have hl : -1 < b := Int.lt_of_mul_lt_mul_left (by rw [mul_neg, mul_one, he]; omega) hk.le
  have hr : b < 2 := Int.lt_of_mul_lt_mul_left (by rw [mul_two, he]; omega) hk.le
  change b = 0 ∨ b = 1
  omega

theorem δ_two (u : X _⦋1⦌ → ℤ) (x : X _⦋2⦌) :
    δ ℤ u x = u (face 0 x) - u (face 1 x) + u (face 2 x) := by
  simp [δ, sum_range_succ, sub_eq_add_neg]

/-- Divide the primitive of k a by k on edges and round down. Subtracting the
resulting integral coboundary leaves a binary cocycle on triangles. -/
theorem binary_rep (a : cocycles ℤ X 2) (ha : Torsion a) :
    ∃ u : X _⦋1⦌ → ℤ, ∀ x, (a.val x - δ ℤ u x = 0 ∨ a.val x - δ ℤ u x = 1) := by
  obtain ⟨k, hk, h⟩ := ha
  obtain ⟨w, hw⟩ : ∃ w, δ ℤ w = k • a.val := h
  refine ⟨fun y => w y/k, fun x => ?_⟩
  have hx := congrFun hw x
  rw [Pi.smul_apply, smul_eq_mul, δ_two] at hx
  rw [δ_two]
  exact rounding _ _ _ _ _ hk hx.symm

theorem cast_binary (a : cocycles ℤ X 2) (ha : Torsion a) (b : cocycles R X 2)
    (hb : ∀ x, b.val x = (a.val x : R)) :
    ∃ b' : cocycles R X 2, b-b' ∈ coboundaries R X 2 ∧ ∀ x, (b'.val x = 0 ∨ b'.val x = 1) := by
  obtain ⟨u, hu⟩ := binary_rep a ha
  let v : X _⦋1⦌ → R := fun x => (u x : R)
  have hv : δ R v ∈ exacts R X 2 := ⟨v, rfl⟩
  let z : cocycles R X 2 := ⟨_, exacts_le R X 2 hv⟩
  refine ⟨b-z, ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact hv
  · intro x
    have he : ((δ ℤ u x : ℤ) : R) = δ R v x := by
      simp only [δ, Int.cast_sum, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, v]
    change b.val x - δ R v x = 0 ∨ b.val x - δ R v x = 1
    rw [hb, ← he, ← Int.cast_sub]
    rcases hu x with hx|hx <;> simp [hx]

theorem binary_factor (A : X.Subcomplex) (α : homology R A m)
    (h : 2 ≤ m) (a : cocycles ℤ X 2) (ha : Torsion a) (b : cocycles R X 2)
    (hb : ∀ x, b.val x = (a.val x : R)) (β : homology R A (m-2))
    (hf : cap A (representative A α) 2 b = β.val) :
    2 * volume A β ≤ volume A α := by
  classical
  obtain ⟨c, hc, hh, hv⟩ := reduced A α
  rw [← cap_congr A c _ (hh.trans (represents A α).2.symm) 2 h] at hf
  obtain ⟨a', hz, he⟩ := cast_binary a ha b hb
  have heq := LinearMap.mem_ker.mp (cap_kills_exacts A c hc 2 h hz)
  rw [map_sub, sub_eq_zero, hf] at heq
  let P := fun j : c.support => a'.val (front 2 j.val) ≠ 0
  have hl := cap_support A c a' β heq.symm (univ.filter P)
    (fun j hj => mem_filter.mpr ⟨mem_univ _, hj⟩)
  obtain ⟨a'', ht, hv'⟩ := subtract_constant A c hc 2 (by decide) (by decide) h a' 1
  have hr : volume A β ≤ (univ.filter (fun j => ¬P j)).card := by
    refine cap_support A c a'' β (ht.trans heq.symm) _ ?_
    intro j hj
    rw [hv', sub_ne_zero] at hj
    exact mem_filter.mpr ⟨mem_univ _, fun hj' => hj' ((he _).resolve_right hj)⟩
  rw [two_mul, ← hv]
  refine le_trans (Nat.add_le_add hl hr) ?_
  rw [card_filter_add_card_filter_not, card_univ, Fintype.card_coe]

end
end CapVolume
