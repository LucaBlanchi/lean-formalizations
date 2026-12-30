module
public import Proofs.Reconstruct.Simple

@[expose] public noncomputable section
namespace WordTests.Reconstruct
open Function
open scoped Classical commutatorElement

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
  {p r s : ℕ} [Fact p.Prime]

theorem oriented (clG : commutator G ≤ Subgroup.center G)
    (clH : commutator H ≤ Subgroup.center H)
    (expG : ∀ a : G, a ^ p = 1) (expH : ∀ a : H, a ^ p = 1)
    (boundG : Nat.card (commutator G) ≤ p^r) (boundH : Nat.card (commutator H) ≤ p^r)
    (sizeG : Nat.card (G ⧸ Subgroup.center G) ≤ p^s)
    (size : Nat.card (H ⧸ Subgroup.center H) ≤ Nat.card (G ⧸ Subgroup.center G))
    (same : Nat.card G = Nat.card H)
    (test : ∀ w : Words s r, (∀ i, w i ∈ simpleWords s) → prob G w = prob H w) :
    Nonempty (G ≃* H) := by
  have full : ∀ w : Words s r, (∀ i, w i ∈ commutator (FreeGroup (Fin s))) →
      prob G w = prob H w := by
    intro w hw
    choose z hz he using fun i => Subgroup.mem_map.mp
      (collect (joint G H s) (joint_cl clG clH) (hw i))
    have eg (x : Fin s → G) : lift r (FreeGroup.lift x) z = lift r (FreeGroup.lift x) w := by
      let m := (Pi.evalMonoidHom (fun _ : Fin s → G => G) x).comp (MonoidHom.fst ((Fin s → G) → G) ((Fin s → H) → H))
      have e : FreeGroup.lift x = m.comp (joint G H s) := by
        apply FreeGroup.ext_hom; intro i; simp [m,joint]
      rw [e]
      exact funext fun i => congrArg m (he i)
    have eh (x : Fin s → H) : lift r (FreeGroup.lift x) z = lift r (FreeGroup.lift x) w := by
      let m := (Pi.evalMonoidHom (fun _ : Fin s → H => H) x).comp (MonoidHom.snd ((Fin s → G) → G) ((Fin s → H) → H))
      have e : FreeGroup.lift x = m.comp (joint G H s) := by
        apply FreeGroup.ext_hom; intro i; simp [m,joint]
      rw [e]
      exact funext fun i => congrArg m (he i)
    simpa only [prob,eg,eh] using test z hz
  obtain ⟨U,_,_,j,g,h,hj,hg,hh⟩ := common G H s
  obtain ⟨x,hx⟩ := spanning clG expG sizeG
  obtain ⟨y,e⟩ := matching expG expH boundG boundH j hj g hg h hh full x
  have fs : Surjective ((coset G).comp (g x)) := by
    rw [← hg] at hx
    exact Surjective.of_comp (g := j) hx
  exact same_group expG expH same _ _ fs (transfer _ _ fs e size) e

theorem recognition {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    {p r s : ℕ} [Fact p.Prime] (clG : commutator G ≤ Subgroup.center G)
    (clH : commutator H ≤ Subgroup.center H)
    (expG : ∀ a : G, a ^ p = 1) (expH : ∀ a : H, a ^ p = 1)
    (boundG : Nat.card (commutator G) ≤ p^r) (boundH : Nat.card (commutator H) ≤ p^r)
    (sizeG : Nat.card (G ⧸ Subgroup.center G) ≤ p^s)
    (sizeH : Nat.card (H ⧸ Subgroup.center H) ≤ p^s) (same : Nat.card G = Nat.card H)
    (test : ∀ w : Words s r, (∀ i, w i ∈ Reconstruct.simpleWords s) → prob G w = prob H w) :
    Nonempty (G ≃* H) := by
  rcases le_total (Nat.card (H ⧸ Subgroup.center H)) (Nat.card (G ⧸ Subgroup.center G)) with e|e
  · exact oriented clG clH expG expH boundG boundH sizeG e same test
  · exact (oriented clH clG expH expG boundH boundG sizeH e same.symm
      (fun w hw => (test w hw).symm)).map MulEquiv.symm

end WordTests.Reconstruct
