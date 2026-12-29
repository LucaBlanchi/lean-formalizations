module

public import Proofs.Cocycle

@[expose] public noncomputable section

namespace NonNormalTower.Decoration

open Classical

variable {B Q : Type} [Group B] [Group Q] {p : ℕ} [hp : Fact p.Prime]
variable (d : Decoration B Q p)

lemma translations {x : Q} (hx : d.orbit x ∈ d.chosen) (z : ZMod p) :
    ∃ g, d.proj g = 1 ∧ d.voltage g x = z := by
  obtain ⟨g, hg, hg'⟩ := d.exact.attains
  have he : d.proj (g^z.val) = 1 := by simp [hg]
  refine ⟨g^z.val, he, ?_⟩
  rw [d.ker_voltage _ _ he hx, ht_pow, hg', Int.mul_ediv_cancel _
    (pospow (p := p) d.k).ne', Int.cast_natCast, ZMod.natCast_zmod_val]

lemma splits (x y : Q) (z w : ZMod p) :
    cls d.lift (x,z) = cls d.lift (y,w) ↔
      d.orbit x = d.orbit y ∧ (d.orbit x ∈ d.chosen ∨ z = w) := by
  rw [same_iff]
  constructor
  · rintro ⟨g,hg⟩
    rw [lift_apply, Prod.mk.injEq] at hg
    refine ⟨(same_iff _ _ _).mpr ⟨g,hg.1⟩,or_iff_not_imp_left.mpr fun h => ?_⟩
    simpa [d.zero _ _ h] using hg.2
  · rintro ⟨he,h⟩
    obtain ⟨g,hg⟩ := (same_iff _ _ _).mp he
    change d.proj g*x = y at hg
    by_cases hx : d.orbit x ∈ d.chosen
    · obtain ⟨a,ha,ha'⟩ := d.translations (he ▸ hx : d.orbit y ∈ d.chosen) (w-(d.voltage g x+z))
      exact ⟨a*g, by rw [map_mul, Equiv.Perm.mul_apply, d.lift_apply g, hg, lift_apply, ha, one_mul,
        ha', sub_add_cancel]⟩
    · exact ⟨g, by rw [d.lift_apply, d.zero _ _ hx, zero_add,hg,h.resolve_left hx]⟩

lemma unchanged {x : Q} (hx : d.orbit x ∉ d.chosen) (z : ZMod p) :
    rank p d.φ d.lift (x,z) = d.k := by
  refine rank_eq ?_ ?_
  · obtain ⟨g,hg,hg'⟩ := d.exact.attains
    exact ⟨g, by simp [d.lift_apply, hg, d.zero _ _ hx],hg'⟩
  · intro g hg
    exact d.exact.divides _ (by simpa [lift_apply] using congrArg Prod.fst hg)

lemma raised {x : Q} (hx : d.orbit x ∈ d.chosen) (z : ZMod p) :
    rank p d.φ d.lift (x,z) = d.k+1 := by
  refine rank_eq ?_ ?_
  · obtain ⟨g,hg,hg'⟩ := d.exact.attains
    have he : d.proj (g^p) = 1 := by simp [hg]
    refine ⟨g^p, ?_, by rw [ht_pow,hg',pow_succ']⟩
    rw [lift_apply, d.ker_voltage _ _ he hx, ht_pow, hg', Int.mul_ediv_cancel _
      (pospow (p := p) d.k).ne', Int.cast_natCast, ZMod.natCast_self, he, one_mul, zero_add]
  · intro g hg
    have he : d.proj g = 1 := by simpa [lift_apply] using congrArg Prod.fst hg
    have hz : d.voltage g x = 0 := by simpa [lift_apply] using congrArg Prod.snd hg
    rw [ker_voltage _ _ _ he hx, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    rw [pow_succ]
    exact (mul_dvd_mul_iff_left (pospow (p := p) d.k).ne').mpr hz |>.trans
      (dvd_of_eq (Int.mul_ediv_cancel' (d.exact.divides _ he)))

end NonNormalTower.Decoration
