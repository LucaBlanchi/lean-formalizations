module

public import Proofs.Integral

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {m : ℕ}

theorem support_partition (A : X.Subcomplex) (c : Chains ℤ X m) (p : ℕ) [Fact p.Prime] :
    (divisible A c p).card + (relativeSupport A (extend (ZMod p) c)).card =
    (relativeSupport A c).card := by
  classical
  have he : relativeSupport A (extend (ZMod p) c) =
      (relativeSupport A c).filter (fun x => ¬(p:ℤ) ∣ c x) := by
    ext x
    simp only [relativeSupport, mem_filter, Finsupp.mem_support_iff]
    change (↑(c x) ≠ (0 : ZMod p) ∧ _) ↔ _
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun h => ⟨⟨fun e => h.1 (e.symm ▸ dvd_zero _), h.2⟩, h.1⟩,
      fun h => ⟨h.2, h.1.2⟩⟩
  rw [he]
  exact card_filter_add_card_filter_not _

theorem betti_support_bound {K : Type v} [Field K] (A : X.Subcomplex)
    (z : Chains K X m) (hz : RelativeCycle A z) (hd : Dualizing A z) :
    bettiMax K X m ≤ (relativeSupport A z).card := by
  let β : homology K A m := ⟨(relations K A m).mkQ z, Submodule.mem_map.mpr
    ⟨z, (mem_cycles A z).mpr hz, rfl⟩⟩
  have hv : volume A β ≤ (relativeSupport A z).card := Nat.sInf_le ⟨z, hz, rfl, rfl⟩
  exact (max_le (betti_le A β z rfl hd 0) (betti_le A β z rfl hd 1)).trans hv

theorem divisible_bound (A : X.Subcomplex) (c : Chains ℤ X m) (hc : RelativeCycle A c)
    (p : ℕ) [Fact p.Prime] (hd : Dualizing A (extend (ZMod p) c)) :
    (divisible A c p).card + bettiMax (ZMod p) X m ≤ (relativeSupport A c).card := by
  refine le_trans ?_ (support_partition A c p).le
  exact Nat.add_le_add_left (betti_support_bound A _ (extend_cycle _ A hc) hd) _

theorem all_signs (A : X.Subcomplex) (c : Chains ℤ X m) (hc : RelativeCycle A c)
    (hd : ∀ (p : ℕ) [Fact p.Prime], Dualizing A (extend (ZMod p) c))
    (h : ∀ (p : ℕ) [Fact p.Prime], (relativeSupport A c).card ≤ bettiMax (ZMod p) X m) :
    ∀ x ∈ relativeSupport A c, (c x).natAbs = 1 := by
  intro x hx
  by_contra hb
  obtain ⟨p,hp,hx'⟩ := Nat.exists_prime_and_dvd hb
  have : Fact p.Prime := ⟨hp⟩
  have hs : 0 < (divisible A c p).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,Int.natCast_dvd.mpr hx'⟩⟩
  have := divisible_bound A c hc p (hd p)
  specialize h p
  omega

theorem sign_volume (A : X.Subcomplex) (α : homology ℤ A m)
    (c : Chains ℤ X m) (hα : (relations ℤ A m).mkQ c = α.val)
    (hd : ∀ (p : ℕ) [Fact p.Prime], Dualizing A (extend (ZMod p) c))
    (h : ∀ (p : ℕ) [Fact p.Prime], (relativeSupport A c).card ≤ bettiMax (ZMod p) X m) :
    integralVolume A α = (relativeSupport A c).card ∧ volume A α = (relativeSupport A c).card := by
  have hc := (mem_cycles A c).mp (by
    obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp α.property
    have := relations_le ℤ A m ((Submodule.Quotient.eq _).mp (hα.trans he.symm))
    simpa only [sub_add_cancel] using (cycles ℤ A m).add_mem this hz)
  have he : mass A c = (relativeSupport A c).card := by
    rw [mass, sum_const_nat (all_signs A c hc hd h), mul_one]
  have hi : integralVolume A α ≤ (relativeSupport A c).card := Nat.sInf_le ⟨c,hc,hα,he⟩
  have hl : (relativeSupport A c).card ≤ volume A α := by
    obtain ⟨z,hz,hβ,hv⟩ := reduced A α
    have hu : Dualizing A (extend (ZMod 2) z) := by
      have heq : (relations (ZMod 2) A m).mkQ (extend (ZMod 2) z) =
          (relations (ZMod 2) A m).mkQ (extend (ZMod 2) c) := by
        apply (Submodule.Quotient.eq _).mpr
        rw [← map_sub]
        exact extend_relations _ A ((Submodule.Quotient.eq _).mp (hβ.trans hα.symm))
      intro d h' a ha
      rw [cap_congr A _ _ heq d h'] at ha
      exact hd 2 d h' a ha
    rw [← hv]
    refine (h 2).trans ?_
    have hb := divisible_bound A z hz 2 hu
    classical
    exact (le_add_self.trans hb).trans (card_le_card (filter_subset _ _))
  have hm : volume A α ≤ integralVolume A α := by
    have hmin : integralVolume A α ∈ { n | ∃ z : Chains ℤ X m, RelativeCycle A z ∧
        (relations ℤ A m).mkQ z = α.val ∧ mass A z = n } :=
      Nat.sInf_mem ⟨_, c, hc, hα, rfl⟩
    obtain ⟨z,hz,hβ,hv⟩ := hmin
    rw [← hv]
    refine le_trans (Nat.sInf_le ⟨z,hz,hβ,rfl⟩) ?_
    rw [card_eq_sum_ones]
    classical
    exact sum_le_sum fun x hx => Int.natAbs_pos.mpr
      (Finsupp.mem_support_iff.mp (mem_filter.mp hx).1)
  exact ⟨hi.antisymm (hl.trans hm), (hm.trans hi).antisymm hl⟩

end
end CapVolume
