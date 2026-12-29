module

public import Proofs.Split

@[expose] public noncomputable section

namespace NonNormalTower.Decoration

open Classical

variable {B Q : Type} [Group B] [Group Q] {p : ℕ} [hp : Fact p.Prime]
variable (d : Decoration B Q p)

abbrev Ledger := (ZMod p × ↥d.chosenᶜ) ⊕ ↥d.chosen

def tag : d.Ledger → Orbits d.lift :=
  Sum.elim (fun a => cls d.lift (a.2.val.out, a.1)) (fun a => cls d.lift (a.val.out, 0))

omit hp in
@[simp] lemma unpack (u : Orbits (base d.proj)) : d.orbit u.out = u := cls_out u

lemma injective_tag : Function.Injective d.tag := by
  rintro (⟨z,u⟩|u) (⟨w,v⟩|v) h
  · simp only [tag, Sum.elim_inl, d.splits, unpack] at h
    obtain ⟨he,hz⟩ := h
    rw [hz.resolve_left u.property, Subtype.ext he]
  · simp only [tag, Sum.elim_inl, Sum.elim_inr, d.splits, unpack] at h
    exact False.elim (u.property (h.1.symm ▸ v.property))
  · simp only [tag, Sum.elim_inl, Sum.elim_inr, d.splits, unpack] at h
    exact False.elim (v.property (h.1 ▸ u.property))
  · simp only [tag, Sum.elim_inr, d.splits, unpack] at h
    rw [Subtype.ext h.1]

lemma surjective_tag : Function.Surjective d.tag := by
  intro u
  induction u using Quotient.inductionOn with
  | _ y =>
    obtain ⟨x,z⟩ := y
    change ∃ a, d.tag a = cls d.lift (x,z)
    by_cases h : d.orbit x ∈ d.chosen
    · exact ⟨.inr ⟨d.orbit x,h⟩, by simp [tag,d.splits,h]⟩
    · exact ⟨.inl (z,⟨d.orbit x,h⟩), by simp [tag,d.splits]⟩

def ledgerEquiv : d.Ledger ≃ Orbits d.lift :=
  Equiv.ofBijective d.tag ⟨d.injective_tag,d.surjective_tag⟩

variable [Finite Q]

omit hp in
lemma ledger_count : Nat.card (ZMod p × ↥d.chosenᶜ) =
    p*(Nat.card (Orbits (base d.proj)) - Nat.card d.chosen) := by
  rw [Nat.card_prod,Nat.card_zmod,← Set.ncard_add_ncard_compl d.chosen,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.add_sub_cancel_left]

theorem number : Nat.card (Orbits d.lift) =
    lifts p (Nat.card (Orbits (base d.proj))) (Nat.card d.chosen) := by
  rw [← Nat.card_congr d.ledgerEquiv, Nat.card_sum, d.ledger_count, lifts]

omit hp [Finite Q] in
lemma rank_out {x : Q × ZMod p} {u : Orbits d.lift} (h : cls d.lift x = u) :
    rank p d.φ d.lift u.out = rank p d.φ d.lift x := by
  obtain ⟨g,hg⟩ := (same_iff _ _ _).mp (h.trans (cls_out u).symm)
  rw [← hg, rank_move]

theorem mass (b : Bool) : contribution p b d.φ d.lift =
    component p b d.k (Nat.card (Orbits (base d.proj))) (Nat.card d.chosen) := by
  let := Fintype.ofFinite (Orbits d.lift)
  let := Fintype.ofFinite (↥d.chosenᶜ)
  let := Fintype.ofFinite (↥d.chosen)
  let f : d.Ledger → ℕ := Sum.elim (fun _ => unitPart p b d.k) (fun _ => unitPart p b (d.k+1))
  have h : contribution p b d.φ d.lift = ∏ a : d.Ledger, f a := by
    symm
    apply Fintype.prod_equiv d.ledgerEquiv
    rintro (⟨z,u⟩|u)
    · rw [d.rank_out (u := d.ledgerEquiv (.inl (z,u))) (x := (u.val.out,z)) rfl, d.unchanged (by rw [d.unpack]; exact u.property)]
      rfl
    · rw [d.rank_out (u := d.ledgerEquiv (.inr u)) (x := (u.val.out,0)) rfl, d.raised (by rw [d.unpack]; exact u.property)]
      rfl
  rw [h, Fintype.prod_sum_type]
  simp only [f, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ledger_count, component]

end NonNormalTower.Decoration
