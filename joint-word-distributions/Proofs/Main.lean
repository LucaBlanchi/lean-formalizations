module
public import Proofs.Tuple

@[expose] public section
noncomputable section
namespace WordTests
variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {r : ℕ}

def AtMost (r : ℕ) (Q : Type) [Group Q] :=
  ∃ k ≤ r, FaithfulTuple k Q

theorem pad : AtMost r G ↔ FaithfulTuple r G := by
  refine ⟨?_,fun h => ⟨r,le_rfl,h⟩⟩
  rintro ⟨k,hk,p,hp⟩
  obtain ⟨q,_⟩ := single_irrep (G := G) (fun _ => False) (fun _ => 1)
    one_ne_zero (fun _ h => h.elim)
  let t (i : Fin r) := if h : i.val < k then p ⟨i.val,h⟩ else q
  refine ⟨t,fun g hg => hp g fun i => ?_⟩
  have e : t (Fin.castLE hk i) = p i := by unfold t; split; rfl; exact False.elim (by rename_i h; exact h i.isLt)
  rw [← e]; exact hg _

omit [Finite G] [Finite H] in
theorem agree_iff : Matches G H r ↔
    (∀ (Q : Type) [Group Q] [Finite Q], AtMost r Q → multiplicity G Q = multiplicity H Q) := by
  exact ⟨fun h Q _ _ a => h Q (visible (pad.mp a)), fun h Q _ _ a => h Q (pad.mpr (faithful a))⟩

theorem all_words (hr : 0 < r) :
    (∀ s, ∀ w : Words s r, prob G w = prob H w) ↔
    (∀ (Q : Type) [Group Q] [Finite Q], AtMost r Q → multiplicity G Q = multiplicity H Q) := by
  exact (classify hr).trans agree_iff

theorem bounded_words (same : Nat.card G = Nat.card H) :
    (∀ s ≤ (Nat.card G).divisors.card - 1, ∀ w : Words s r, prob G w = prob H w) ↔
    (∀ (Q : Type) [Group Q] [Finite Q], AtMost r Q → multiplicity G Q = multiplicity H Q) := by
  exact (finite_test same).trans agree_iff

theorem recognize (same : Nat.card G = Nat.card H) (hG : AtMost r G)
    (test : ∀ s ≤ (Nat.card G).divisors.card - 1, ∀ w : Words s r, prob G w = prob H w) :
    Nonempty (G ≃* H) := by
  have he := recover same test (visibility.mpr (pad.mp hG))
  let : Nonempty (Epi G G) := ⟨⟨MonoidHom.id _,Function.surjective_id⟩⟩
  have pos : 0 < epis H G := he ▸ (Nat.card_pos (α := Epi G G))
  obtain ⟨p,hp⟩ := (Nat.card_pos_iff.mp pos).1
  exact ⟨(MulEquiv.ofBijective p ((Nat.bijective_iff_surjective_and_card p).mpr ⟨hp,same.symm⟩)).symm⟩

end WordTests
