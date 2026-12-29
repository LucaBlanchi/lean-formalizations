module
public import Proofs.Orbit
@[expose] public section
noncomputable section
namespace StrongSiblings.Data.G
variable {H J : Type} [Group H] [Group J]

variable {M : Type} [Group M]
theorem refl_sim (U : Subgroup H) : Similar U U :=
  ⟨⟨MulEquiv.refl _⟩,Iff.rfl,Iff.rfl,Iff.rfl⟩
theorem Similar.rev {U : Subgroup H} {T : Subgroup J} (h : Similar U T) : Similar T U :=
  ⟨⟨h.1.some.symm⟩,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩
theorem Similar.trans {U : Subgroup H} {T : Subgroup J} {P : Subgroup M}
    (h : Similar U T) (k : Similar T P) : Similar U P :=
  ⟨⟨h.1.some.trans k.1.some⟩,h.2.1.trans k.2.1,h.2.2.1.trans k.2.2.1,h.2.2.2.trans k.2.2.2⟩

def paint (M : Type) [Group M] (c : Quotient (orbit H)) : Set (Proper M) × ℕ :=
  ({U | Similar U.val c.out.val},Nat.card {U : Proper H // oq U = c})

theorem painted (M : Type) [Group M] (U : Proper H) :
    (paint M (oq U)).1 = {x | Similar x.val U.val} := by
  obtain ⟨a,ha⟩ := (oq_eq _ U).mp (Quotient.out_eq (oq U))
  have hs : Similar (oq U).out.val U.val := by
    have H := act_sim a (oq U).out
    rw [ha] at H
    exact H
  exact Set.ext fun _ => ⟨fun h => Similar.trans h hs,fun h => Similar.trans h hs.rev⟩

theorem quota (M : Type) [Group M] [Finite H] (c : Quotient (orbit H)) :
    Nat.card {U : Proper H // oq U = c} = max 1 (paint M c).2 := by
  have hn : Nonempty {U : Proper H // oq U = c} := ⟨c.out,Quotient.out_eq c⟩
  exact (max_eq_right (Nat.card_pos (α := {U : Proper H // oq U = c}))).symm

def SC {H : Type} [Group H] (U T : Subgroup H) :=
  ∃ g : H, ∀ x : H, x ∈ U ↔ g*x*g⁻¹ ∈ T

theorem sc_iff (U T : Proper H) : SC U.val T.val ↔ oq U = oq T := by
  simp only [SC,oq_eq,act_eq]

theorem regroup [Finite H] [Finite J] (hc : Nat.card H = Nat.card J)
    (E : Proper H ≃ Proper J) (he : ∀ U, Similar U.val (E U).val ∧
      Nat.card (Subgroup.normalizer (U.val : Set H)) =
        Nat.card (Subgroup.normalizer ((E U).val : Set J))) :
    ∃ F : Proper H ≃ Proper J, (∀ U, Similar U.val (F U).val) ∧
    ∀ U T, SC U.val T.val ↔ SC (F U).val (F T).val := by
  have h (U : Proper H) : paint H (oq (E U)) = paint H (oq U) := by
    apply Prod.ext
    · rw [painted,painted]
      exact Set.ext fun _ => ⟨fun h => Similar.trans h (he U).1.rev,
        fun h => Similar.trans h (he U).1⟩
    change Nat.card {T : Proper J // oq T = oq (E U)} = Nat.card {T : Proper H // oq T = oq U}
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Subgroup.normalizer (U.val : Set H)))
    rw [← orbit_card,(he U).2,← orbit_card,hc]
  obtain ⟨F,hF,hg⟩ := Partition.regroup oq oq (paint H) (paint H) (fun c => max 1 c.2)
    (fun c => lt_of_lt_of_le Nat.one_pos (le_max_left _ _)) (quota H) (quota H) E h
  refine ⟨F,fun U => ?_,fun U T => by rw [sc_iff,sc_iff,hg]⟩
  have H' := congrArg Prod.fst (hF U)
  rw [painted,painted] at H'
  exact (Set.ext_iff.mp H' U).mpr (refl_sim U.val)

