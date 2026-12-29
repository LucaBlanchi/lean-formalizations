module
public import Proofs.Partition
@[expose] public section
noncomputable section
namespace StrongSiblings.Data.G
variable {H J : Type} [Group H] [Group J]


def act (a : H) (U : Proper H) : Proper H :=
  ⟨U.val.map (MulAut.conj a).toMonoidHom, by
    intro he
    apply U.property
    apply top_unique
    intro x _
    have hx : MulAut.conj a x ∈ U.val.map (MulAut.conj a).toMonoidHom := by rw [he]; trivial
    simpa only [MulEquiv.symm_apply_apply] using Subgroup.mem_map_equiv.mp hx⟩

theorem mem_act (a x : H) (U : Proper H) :
    MulAut.conj a x ∈ (act a U).val ↔ x ∈ U.val := by
  change _ ∈ U.val.map (MulAut.conj a).toMonoidHom ↔ _
  rw [Subgroup.mem_map_equiv,MulEquiv.symm_apply_apply]

theorem act_eq (a : H) (U T : Proper H) :
    act a U = T ↔ ∀ x : H, x ∈ U.val ↔ a*x*a⁻¹ ∈ T.val := by
  constructor
  · rintro rfl x
    exact (mem_act a x U).symm
  intro h; apply Subtype.ext; apply Subgroup.ext
  intro x
  obtain ⟨x,rfl⟩ := (MulAut.conj a).surjective x
  rw [mem_act]; exact h x

theorem act_mul (a b : H) (U : Proper H) : act (a*b) U = act a (act b U) := by
  rw [act_eq]
  intro x
  change _ ↔ MulAut.conj (a*b) x ∈ _
  rw [map_mul,MulAut.mul_apply,mem_act,mem_act]

@[simp] theorem act_one (U : Proper H) : act 1 U = U := by simp [act_eq]
theorem act_inj (a : H) : Function.Injective (act a) := by
  intro U T he
  simpa only [← act_mul,inv_mul_cancel,act_one] using congrArg (act a⁻¹) he

def orbit (H : Type) [Group H] : Setoid (Proper H) where
  r U T := ∃ a : H, act a U = T
  iseqv :=
    { refl := fun U => ⟨1,act_one U⟩
      symm := by rintro x _ ⟨a,rfl⟩; exact ⟨a⁻¹,by rw [← act_mul,inv_mul_cancel,act_one]⟩
      trans := by rintro x _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨b*a,act_mul _ _ _⟩ }

abbrev oq (U : Proper H) := Quotient.mk (orbit H) U
theorem oq_eq (U T : Proper H) : oq U = oq T ↔ ∃ a : H, act a U = T :=
  ⟨Quotient.exact,@Quotient.sound _ (orbit H) U T⟩

theorem act_sim (a : H) (U : Proper H) : Similar U.val (act a U).val := by
  let E := MulAut.conj a
  have HC (P : Subgroup H) [P.Normal] : U.val = P ↔ (act a U).val = P := by
    have HN : a ∈ Subgroup.normalizer (P : Set H) := by rw [Subgroup.normalizer_eq_top]; trivial
    rw [SetLike.ext_iff,SetLike.ext_iff]
    conv_rhs => rw [E.surjective.forall]
    exact forall_congr' fun x => iff_congr (mem_act a x U).symm
      (Subgroup.mem_normalizer_iff.mp HN x)
  exact ⟨⟨{ toEquiv := E.toEquiv.subtypeEquiv (fun x => (mem_act a x U).symm)
            map_mul' := fun x y => Subtype.ext (map_mul E x.val y.val) }⟩, HC _,HC _,HC _⟩

theorem orbit_card [Finite H] (U : Proper H) : Nat.card H =
    Nat.card {T : Proper H // oq T = oq U} *
    Nat.card (Subgroup.normalizer (U.val : Set H)) := by
  let f : H → {T : Proper H // oq T = oq U} :=
    fun a => ⟨act a U,((oq_eq _ _).mpr ⟨a,rfl⟩).symm⟩
  apply Partition.constant f
  intro T
  obtain ⟨a,ha⟩ := (oq_eq _ _).mp T.property.symm
  apply Nat.card_congr
  apply Equiv.symm
  apply (Equiv.mulLeft a).subtypeEquiv
  intro b
  rw [Subgroup.mem_normalizer_iff,← act_eq]
  conv_rhs => rw [Subtype.ext_iff]
  change act b U = U ↔ act (a*b) U = T.val
  rw [← ha,act_mul,(act_inj a).eq_iff]

