module
public import Proofs.Reconstruct.Generators
public import Proofs.Reconstruct.Match
@[expose] public noncomputable section
namespace WordTests.Reconstruct
open Function
open scoped Classical commutatorElement

variable {G H U : Type} [Group G] [Group H] [Group U]

theorem balance {X Y A : Type} [Finite X] [Finite Y] {f : A → X} {g : A → Y}
    (hf : Surjective f) (h : ∀ a b, g a = g b → f a = f b)
    (size : Nat.card Y ≤ Nat.card X) :
    Surjective g ∧ ∀ a b, f a = f b → g a = g b := by
  choose t ht using hf
  have inj : Injective (g ∘ t) := fun x y e => by
    simpa [ht] using h (t x) (t y) e
  have eq := le_antisymm (Nat.card_le_card_of_injective _ inj) size
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have sur := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simpa [Nat.card_eq_fintype_card] using eq⟩).2
  have all (a : A) : g (t (f a)) = g a := by
    obtain ⟨x,hx⟩ := sur (g a)
    rwa [← h (t x) a hx,ht]
  exact ⟨Surjective.of_comp sur, fun a b e => (all a).symm.trans (by rw [e,all])⟩

theorem decompose (f : U →* G) (hf : Surjective ((coset G).comp f)) (x : G) :
    ∃ a : U, ∃ z : Subgroup.center G, f a * z.val = x := by
  obtain ⟨a,ha⟩ := hf (coset G x)
  exact ⟨a, ⟨(f a)⁻¹*x, QuotientGroup.eq.mp ha⟩, mul_inv_cancel_left _ _⟩

theorem central (f : U →* G) (g : U →* H) (hf : Surjective ((coset G).comp f))
    (eq : core f = core g) {a : U} (ha : g a ∈ Subgroup.center H) :
    f a ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨u,z,rfl⟩ := decompose f hf x
  have hz : ⁅u,a⁆ ∈ core g :=
    ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
      by change g ⁅u,a⁆ = 1
         rw [map_commutatorElement]
         exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp ha _)⟩
  rw [← eq] at hz
  have he : f ⁅u,a⁆ = 1 := hz.2
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at he
  rw [mul_assoc, ← Subgroup.mem_center_iff.mp z.2,← mul_assoc,he,mul_assoc]

theorem transfer [Finite G] [Finite H] (f : U →* G) (g : U →* H)
    (hf : Surjective ((coset G).comp f)) (eq : core f = core g)
    (size : Nat.card (H ⧸ Subgroup.center H) ≤ Nat.card (G ⧸ Subgroup.center G)) :
    Surjective ((coset H).comp g) := by
  refine (balance (g := (coset H).comp g) hf ?_ size).1
  intro a b hab
  apply QuotientGroup.eq.mpr
  rw [← map_inv,← map_mul]
  apply central f g hf eq
  rw [map_mul,map_inv]
  exact QuotientGroup.eq.mp hab

end WordTests.Reconstruct
