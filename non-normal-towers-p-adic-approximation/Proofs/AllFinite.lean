module

public import Proofs.Criterion

/-! Testing all coset actions controls every finite continuous action,
with no dependence on the size of the action. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Filter Topology

variable {E X : Type} [Group E]

def fibreEquiv (α : Motion E X) (u : Orbits α) :
    (E ⧸ fix α u.out) ≃ {x // cls α x = u} := by
  let f : (E ⧸ fix α u.out) → {x // cls α x = u} :=
    Quotient.lift (fun g => ⟨α g u.out,by simp⟩)
      (fun g k hk => Subtype.ext ((fix_iff α u.out g k).mp (Quotient.sound hk)))
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using QuotientGroup.induction_on with
    | _ g =>
      induction b using QuotientGroup.induction_on with
      | _ h => exact fun he => (fix_iff _ _ g h).mpr (congrArg Subtype.val he)
  · rintro ⟨y,hy⟩
    obtain ⟨g,hg⟩ := (same_iff _ _ _).mp ((cls_out u).trans hy.symm)
    exact ⟨↑g,Subtype.ext hg⟩

lemma fibre_move (α : Motion E X) (u : Orbits α) (h : E) (x : E ⧸ fix α u.out) :
    (fibreEquiv α u (cosets _ h x)).val = α h (fibreEquiv α u x).val := by
  induction x using QuotientGroup.induction_on with
  | _ k => change α (h*k) u.out = α h (α k u.out); simp

def fixedFibre (α : Motion E X) (u : Orbits α) (H : Subgroup E) :
    fixed (cosets (fix α u.out)) H ≃ {x : fixed α H // cls α x.val = u} := by
  let e := fibreEquiv α u
  let f : fixed (cosets (fix α u.out)) H → {x : fixed α H // cls α x.val = u} :=
    fun z => ⟨⟨(e z).val,fun h hh => by
      rw [←fibre_move, z.property h hh]⟩,(e z).property⟩
  apply Equiv.ofBijective f
  constructor
  · exact fun a b he => Subtype.ext (e.injective (Subtype.ext
      (congrArg (fun x : {x : fixed α H // cls α x.val = u} => x.val.val) he)))
  · rintro ⟨⟨x,hx⟩,he⟩
    obtain ⟨z,hz⟩ := e.surjective ⟨x,he⟩
    refine ⟨⟨z,fun h hh => e.injective (Subtype.ext ?_)⟩,Subtype.ext (Subtype.ext (congrArg (fun r : {x // cls α x = u} => r.val) hz))⟩
    change (fibreEquiv α u (cosets _ h z)).val = (fibreEquiv α u z).val
    rw [fibre_move,show fibreEquiv α u z = _ from hz]
    exact hx h hh

variable [TopologicalSpace E] [IsTopologicalGroup E] {H N : Subgroup E} {b : ℕ}

lemma finite_of_test [Finite X] (test : ∀ L, Open L → points H L ≡ L.index [MOD b])
    (α : Motion E X) (op : Open N) (ker : N ≤ α.ker) :
    (fixed α H).ncard ≡ Nat.card X [MOD b] := by
  let := Fintype.ofFinite (Orbits α)
  change Nat.card (fixed α H) ≡ Nat.card X [MOD b]
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv (fun x : fixed α H => cls α x.val)),
    ←Nat.card_congr (Equiv.sigmaFiberEquiv (cls α)), Nat.card_sigma, Nat.card_sigma,
    ←ZMod.natCast_eq_natCast_iff,Nat.cast_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [←Nat.card_congr (fixedFibre α u H),←Nat.card_congr (fibreEquiv α u),
    ZMod.natCast_eq_natCast_iff]
  apply test (fix α u.out)
  apply Subgroup.isOpen_mono _ op
  intro g hg
  change α g u.out = u.out
  rw [MonoidHom.mem_ker.mp (ker hg)]; rfl

lemma TransitiveTest.small [CompactSpace E] {p : ℕ} [hp : Fact p.Prime] {T : ℕ → Subgroup E}
    (test : TransitiveTest p T) (N : Subgroup E) [N.Normal] (op : Open N) :
    ∀ᶠ i in atTop, T i ≤ N := by
  have := op.index
  filter_upwards [test N.index] with i hi
  by_contra ht
  have none : fixed (cosets N) (T i) = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨y,hy⟩
    apply ht
    intro g hg
    have hh := hy g hg
    rw [normal_cosets,base_app] at hh
    exact (QuotientGroup.eq_one_iff _).mp (mul_right_cancel (hh.trans (one_mul _).symm))
  have h := hi N op
  rw [points,none,Set.ncard_empty] at h
  exact (Subgroup.FiniteIndex.index_ne_zero (H:=N)) (h.eq_of_lt_of_lt (pow_pos hp.out.pos _) (Nat.lt_pow_self hp.out.one_lt)).symm

end NonNormalTower
