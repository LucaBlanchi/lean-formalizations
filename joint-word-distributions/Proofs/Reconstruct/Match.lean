module
public import Proofs.Reconstruct.Law

@[expose] public noncomputable section
namespace WordTests.Reconstruct
open Function
open scoped Classical commutatorElement

variable {G H U : Type} [Group G] [Group H] [Group U] [Finite G] [Finite H] [Finite U]
  {p r s : ℕ} [Fact p.Prime]

def core (f : U →* G) := commutator U ⊓ f.ker

theorem matching (expG : ∀ a : G, a ^ p = 1) (expH : ∀ a : H, a ^ p = 1)
    (boundG : Nat.card (commutator G) ≤ p^r) (boundH : Nat.card (commutator H) ≤ p^r)
    (j : FreeGroup (Fin s) →* U) (hj : Surjective j)
    (g : (Fin s → G) → U →* G) (hg : ∀ x, (g x).comp j = FreeGroup.lift x)
    (h : (Fin s → H) → U →* H) (hh : ∀ x, (h x).comp j = FreeGroup.lift x)
    (test : ∀ w : Words s r, (∀ i, w i ∈ commutator (FreeGroup (Fin s))) →
      prob G w = prob H w) (x : Fin s → G) :
    ∃ y, core (g x) = core (h y) := by
  let := Fintype.ofFinite (Subgroup U)
  apply match_of_law (fun a => core (g a)) (fun b => core (h b)) _ x
  intro D
  by_cases le : D ≤ commutator U
  · have e := poly p _ _ (restrict_test j g hg h hh test D ((map_derived hj).symm ▸ le))
    simp_rw [indicator expG boundG D le,indicator expH boundH D le] at e
    rw [mul_avg,mul_avg] at e
    simpa [core, le_inf_iff, le] using mul_left_cancel₀ (filt_one Fact.out r) e
  · simp [core,le_inf_iff,le]


end WordTests.Reconstruct
