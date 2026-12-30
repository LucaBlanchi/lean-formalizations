module
public import Proofs.Permutations.Names

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names

open Equiv Topology
variable {G A : Type} [Group G] {B : ℕ → Type} [∀ p, Fintype (B p)]
    {V : Type} [Fintype V] {π : ∀ p : ℕ, A → B p} {d : (G → A) → (G → A) → ℝ}
    {μ : Set (G → A) → ℝ}

variable {ε : ℝ} {p : ℕ}

theorem lower_pack (hc : Compatible π d)
    (hs : ∀ x y, d x y < ε → π p (x 1) = π p (y 1)) (t : Test G) (σ : G →* Perm V) :
    rate (Fintype.card V) (words π μ p t σ).card ≤ pack π d μ ε t σ := by
  let T := words π μ p t σ
  have he (w : T) : ∃ f : V → A, Good π μ t (name σ f) ∧ π p ∘ f = w.val :=
    (mem_filter.mp w.property).2
  choose f hg hp using he
  let u := fun w => name σ (f w)
  have read (w : T) (v : V) : π p (u w v 1) = w.val v := by
    simpa [u,name] using congrFun (hp w) v
  have hi : Injective u := by
    intro w w' h
    exact Subtype.ext (funext fun v => (read w v).symm.trans (by rw [h,read]))
  let S := T.attach.image u
  have hm : models π d μ t σ ε S := by
    constructor
    · intro φ hφ
      obtain ⟨w,_,rfl⟩ := mem_image.mp hφ
      refine ⟨hg w, fun g _ => ?_⟩
      have eq (v : V) : u w (σ g v) = fun h => u w v (h*g) := by
        funext h
        simp [u,name]
      simp_rw [eq,hc.zero]
      simp
      positivity
    · intro φ hφ ψ hψ h
      obtain ⟨w,_,rfl⟩ := mem_image.mp hφ
      obtain ⟨w',_,rfl⟩ := mem_image.mp hψ
      by_contra! hsmall
      exact h (congrArg u (Subtype.ext (funext fun v => (read w v).symm.trans
        ((hs _ _ (hsmall v)).trans (read w' v)))))
  have hcard : S.card = T.card := by
    unfold S
    rw [card_image_of_injective _ hi,card_attach]
  exact le_iSup_of_le S (le_iSup_of_le hm (by rw [hcard]))

theorem exact_le (hc : Compatible π d) {W : ℕ → Type} [∀ i, Fintype (W i)]
    (σ : ∀ i, G →* Perm (W i)) : exactRate π μ σ ≤ entropy π d μ σ := by
  refine iSup_le fun p => ?_
  obtain ⟨ε,he,hs⟩ := hc.separated p
  refine le_iSup_of_le (⟨ε,he⟩ : Set.Ioi (0:ℝ)) (iInf_mono fun t => ?_)
  exact limsup_le_limsup (Eventually.of_forall (fun i => lower_pack hc hs t (σ i)))


end Names

end SoficEntropy.Permutations
