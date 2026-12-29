module

public import Proofs.Deck

/-! Transfer for arbitrary finite deck actions of invertible order.
The cocycle representative and the coboundary witness are averaged
separately. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module

variable {Q A B R : Type} [Group Q] [CommRing R] [AddCommGroup A] [AddCommGroup B]
  [Module R A] [Module R B]

lemma lift_average (S : Subgroup Q) [Finite S] (unit : IsUnit (Nat.card S : R))
    (ρ : Q →* Module.End R A) (f : A →ₗ[R] B) (a : A)
    (inv : ∀ s ∈ S, f (ρ s a) = f a) :
    ∃ b : linFixed ρ S, f b.val = f a := by
  let := Fintype.ofFinite S
  obtain ⟨u,hu⟩ := unit
  let b := ∑ s : S, ρ s a
  have fix : b ∈ linFixed ρ S := by
    intro g hg
    unfold b
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨g,hg⟩ : S)) _ _ fun s => by
      change ρ g (ρ s a) = ρ (g * ↑s) a
      rw [map_mul]; rfl
  refine ⟨⟨(↑u⁻¹:R) • b,(linFixed ρ S).smul_mem _ fix⟩,?_⟩
  have val : f b = (Nat.card S : R) • f a := by
    unfold b
    rw [map_sum]
    simp only [inv _ (Subtype.property _),Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,
      Nat.cast_smul_eq_nsmul]
  rw [map_smul,val,←hu,smul_smul,Units.inv_mul,one_smul]

namespace Deck

variable (C : Deck Q R A B) (S : Subgroup Q) [Finite S]

theorem inclusion_bij (unit : IsUnit (Nat.card S : R)) :
    Function.Bijective (C.inclusion S) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    obtain ⟨b,rfl⟩ := Submodule.mkQ_surjective _ z
    have e : (LinearMap.range C.δ).mkQ b.val = 0 := congrArg Subtype.val hz
    have m : b.val ∈ LinearMap.range C.δ := by
      rw [←Submodule.ker_mkQ (LinearMap.range C.δ),LinearMap.mem_ker]; exact e
    obtain ⟨a,ha⟩ := m
    obtain ⟨c,hc⟩ := lift_average S unit C.src C.δ a (fun s hs => by
      rw [C.equivariant,ha,b.property s hs])
    rw [←LinearMap.mem_ker,Submodule.ker_mkQ]
    exact ⟨c,Subtype.ext (hc.trans ha)⟩
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨c,hc⟩ := lift_average S unit C.tgt (LinearMap.range C.δ).mkQ b
      (fun s hs => by rw [←C.action_mk];exact hy s hs)
    exact ⟨(LinearMap.range (C.restricted S)).mkQ c,Subtype.ext hc⟩

def transfer (unit : IsUnit (Nat.card S : R)) : C.downstairs S ≃ₗ[R] linFixed C.action S :=
  LinearEquiv.ofBijective _ (C.inclusion_bij S unit)

end Deck

end NonNormalTower
