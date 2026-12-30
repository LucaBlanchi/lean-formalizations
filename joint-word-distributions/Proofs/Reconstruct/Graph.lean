module
public import Proofs.Reconstruct.Product

@[expose] public noncomputable section
namespace WordTests.Reconstruct
open Function
open scoped Classical commutatorElement

variable {G H L U : Type} [Group G] [Group H] [Group L] [Group U]

theorem reduce (f : U →* G) (g : U →* H) (q : L →* U) (hq : Surjective q)
    (matchq : core (f.comp q) = core (g.comp q)) : core f = core g := by
  ext a
  change (a ∈ commutator U ∧ f a = 1) ↔ (a ∈ commutator U ∧ g a = 1)
  by_cases ha : a ∈ commutator U
  · have hb := ha
    rw [← map_derived hq] at hb
    obtain ⟨b,hb,rfl⟩ := hb
    have e : b ∈ core (f.comp q) ↔ b ∈ core (g.comp q) := by rw [matchq]
    change (b ∈ commutator L ∧ f (q b) = 1) ↔ (b ∈ commutator L ∧ g (q b) = 1) at e
    exact ⟨fun h => ⟨ha,(e.mp ⟨hb,h.2⟩).2⟩,fun h => ⟨ha,(e.mpr ⟨hb,h.2⟩).2⟩⟩
  · simp [ha]

theorem little (f : U →* G) (g : U →* H) (fs : Surjective ((coset G).comp f))
    (eq : core f = core g) (jointly : ∀ a, f a = 1 → g a = 1 → a = 1)
    (L : Subgroup U) (sub : ∀ a ∈ L, f a ∈ Subgroup.center G → a ∈ commutator U)
    (span : ∀ a : U, ∃ l : L, ∃ n : U, f n ∈ Subgroup.center G ∧ l.val * n = a) :
    Injective (f.comp L.subtype) ∧ Surjective ((coset G).comp (f.comp L.subtype)) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro l hl
    change f l.val = 1 at hl
    have h : l.val ∈ core f :=
      ⟨sub _ l.2 (by rw [hl]; exact Subgroup.one_mem _),hl⟩
    rw [eq] at h
    exact Subtype.ext (jointly _ hl h.2)
  · intro x
    obtain ⟨a,rfl⟩ := fs x
    obtain ⟨l,n,hn,rfl⟩ := span a
    refine ⟨l,?_⟩
    apply QuotientGroup.eq.mpr
    change (f l.val)⁻¹ * f (l.val*n) ∈ _
    rwa [map_mul,inv_mul_cancel_left]

variable [Finite G] [Finite H] {p : ℕ} [Fact p.Prime]

theorem graph_iso [Finite U] (expG : ∀ a : G, a ^ p = 1) (expH : ∀ a : H, a ^ p = 1)
    (same : Nat.card G = Nat.card H) (f : U →* G) (g : U →* H)
    (fs : Surjective ((coset G).comp f)) (gs : Surjective ((coset H).comp g))
    (jointly : ∀ a, f a = 1 → g a = 1 → a = 1) (eq : core f = core g) :
    Nonempty (G ≃* H) := by
  have exp : ∀ a : U, a ^ p = 1 := fun a => jointly _
    (by rw [map_pow,expG]) (by rw [map_pow,expH])
  let N := (Subgroup.center G).comap f
  obtain ⟨L,hL,hN⟩ := supplement exp N
  obtain ⟨fi,fo⟩ := little f g fs eq jointly L hN (fun a => by
    obtain ⟨l,n,e⟩ := hL a
    exact ⟨l,n.val,n.property,e⟩)
  obtain ⟨gi,go⟩ := little g f gs eq.symm (fun a h h' => jointly a h' h) L
    (fun a ha h => hN a ha (central f g fs eq h)) (fun a => by
      obtain ⟨l,n,e⟩ := hL a
      exact ⟨l,n.val,central g f gs eq.symm (a := n.val) n.property,e⟩)
  exact product_iso expG expH same _ _ fi gi fo go

theorem same_group (expG : ∀ a : G, a ^ p = 1) (expH : ∀ a : H, a ^ p = 1)
    (same : Nat.card G = Nat.card H) (f : U →* G) (g : U →* H)
    (fs : Surjective ((coset G).comp f)) (gs : Surjective ((coset H).comp g))
    (eq : core f = core g) : Nonempty (G ≃* H) := by
  let m := f.prod g
  let u := (MonoidHom.fst G H).comp m.range.subtype
  let v := (MonoidHom.snd G H).comp m.range.subtype
  apply graph_iso expG expH same u v
  · exact Surjective.of_comp (g := m.rangeRestrict) fs
  · exact Surjective.of_comp (g := m.rangeRestrict) gs
  · exact fun a h h' => Subtype.ext (Prod.ext h h')
  · exact reduce u v _ m.rangeRestrict_surjective eq

end WordTests.Reconstruct
