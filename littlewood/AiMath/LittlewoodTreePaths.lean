module

public import AiMath.LittlewoodDenseExposure
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

/-- The event on the full product space of fresh choices, with no
conditioning on earlier acceptance. -/
def follows {b : ℕ} : {cs : List ℕ} → BoundedExposure b cs →
    (Fin cs.length → Fin b) → Prop
  | _, .leaf a, _ => a=true
  | _, .node ps ch, w => w 0 ∈ ps ∧ follows (ch (w 0)) (fun i => w i.succ)

/-- Split an accepted full word into its first passing choice and the
accepted suffix. This is a bijection, not a probability assumption. -/
noncomputable def nodeAcceptedEquiv {b c : ℕ} {cs : List ℕ}
    (ps : Finset (Fin b)) (ch : Fin b → BoundedExposure b cs) :
    {w : Fin (cs.length+1) → Fin b // follows (.node (c:=c) ps ch) w} ≃
      (Σ i : ps, {v : Fin cs.length → Fin b // follows (ch i.val) v}) where
  toFun w := ⟨⟨w.val 0,w.property.1⟩,⟨fun i => w.val i.succ,w.property.2⟩⟩
  invFun p := ⟨Fin.cons p.1.val p.2.val, by
    change p.1.val ∈ ps ∧ follows (ch p.1.val) p.2.val
    exact ⟨p.1.property,p.2.property⟩⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨i,hi⟩,⟨v,hv⟩⟩
    rfl

/-- The recursive tree count equals the cardinality of its event on all
b^m equally likely choice words. -/
theorem follows_card {b : ℕ} {cs : List ℕ} (t : BoundedExposure b cs) :
    Fintype.card {w : Fin cs.length → Fin b // follows t w}=acceptedCount t := by
  induction t with
  | leaf a => cases a <;> simp [follows, acceptedCount]
  | @node c cs ps ch ih =>
    calc
      _ = Fintype.card (Σ i : ps, {v : Fin cs.length → Fin b // follows (ch i.val) v}) :=
        Fintype.card_congr (nodeAcceptedEquiv (c:=c) ps ch)
      _ = ∑ i : ps, acceptedCount (ch i.val) := by
        rw [Fintype.card_sigma]
        simp_rw [ih]
      _ = acceptedCount (.node (c:=c) ps ch) :=
        Finset.sum_coe_sort ps (fun i => acceptedCount (ch i))

/-- Exact cardinal bound on the unconditioned sample space. -/
theorem follows_card_bound {b : ℕ} {cs : List ℕ}
    (t : BoundedExposure b cs) (ht : BoundedValid t) :
    (Finset.univ.filter (fun w : Fin cs.length → Fin b => follows t w)).card ≤ cs.prod := by
  rw [← Fintype.card_subtype, follows_card]
  exact bounded_exposure_count t ht

#print axioms follows_card
#print axioms follows_card_bound
end AiMath.Littlewood
