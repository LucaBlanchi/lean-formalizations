module
public import Proofs.Transport.Identity

@[expose] public noncomputable section
namespace JSJLocal.Transport
open Function Finset Filter
open scoped Classical

open Convexity
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
variable {P : Type*} {A : Set Z} {B : Set X}

/-- Only the prisms belonging to the finite active set can leave A.
Different choices of lifts on the faces are compared by permutations of P. -/
structure System (B : Set X) (A : Set Z) (P : Type*) where
  track : ∀ {d : ℕ}, Sim X d → P → Hom Z d
  active : ∀ {d : ℕ}, Sim X d → Finset P
  trivial : ∀ {d : ℕ} (σ : Sim X d) v, v ∉ active σ → ∀ u, track σ v u ∈ A
  boundary : ∀ {d : ℕ} (σ : Sim X d), Set.range σ ⊆ B → active σ = ∅
  compat : ∀ {d : ℕ} (σ : Sim X (d+1)) (j : Fin (d+2)), ∃ e : P ≃ P,
    ∀ v, side (track σ v) j = track (face σ j) (e v)

variable (S : System B A P)

def transfer (σ : Sim X n) (f : Hom Z n → ℤ) : ℤ :=
  ∑ v ∈ S.active σ, f (S.track σ v)

theorem side_sum (σ : Sim X (n+1)) (j : Fin (n+2)) (f : Hom Z n → ℤ)
    (hf : ∀ H, (∀ u, H u ∈ A) → f H = 0) :
    transfer S (face σ j) f = ∑ v ∈ S.active σ, f (side (S.track σ v) j) := by
  obtain ⟨e, he⟩ := S.compat σ j
  simp_rw [he]
  let g := fun v => f (S.track (face σ j) v)
  let t := (S.active σ).map e.toEmbedding
  have eq : ∑ v ∈ S.active σ, g (e v) = ∑ w ∈ t, g w := (sum_map (S.active σ) e.toEmbedding g).symm
  change _ = ∑ v ∈ S.active σ, g (e v)
  rw [eq]
  refine Eq.trans (b := ∑ w ∈ S.active (face σ j) ∪ t, g w)
    (sum_subset subset_union_left (fun w _ hw => hf _ (S.trivial _ w hw)))
    (sum_subset subset_union_right ?_).symm
  intro w _ hw
  obtain ⟨v,rfl⟩ := e.surjective w
  have hv : v ∉ S.active σ := fun h => hw (mem_map.mpr ⟨v,h,rfl⟩)
  unfold g
  rw [← he]
  exact hf _ (fun u => S.trivial σ v hv (u.1,u.2.map j.succAbove))

end JSJLocal.Transport
