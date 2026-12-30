module

public import Proofs.Single.Front

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
namespace Local
open Matrix Power Power.Congruence
variable {p s : ℕ} [hp : Fact p.Prime]
open Covers Affine
variable (hs : 2 ≤ s)
variable {H : Type} [Group H] {N m : ℕ} (q : Space p s →* H) (hq : Function.Surjective q)
    (hi : stage p hs N ≤ q.ker) (lo : q.ker ≤ stage p hs m)

variable (π : M p s →* Layer p s) (hπ : Function.Surjective π)
    (ht : ∀ g : M p s, proj p (3*s) g.val = 1 → π g = 1)
    (hm : 3*s ≤ m)
    {Y I U : Type} [Fintype Y] [Fintype U]
    (F : Y → C (Tokens p) (Layer p s) I)
    (keep : I → Prop) (r : ℕ) (b w u v : ℤ_[p])
    (θ : GroupOf U (column F).word →* Space p s)
    (hf : fitting p (dense p s) π (invmark (mark (Covers.marking r b w u v) keep)) (column F) θ)

include lo ht hm in
lemma deep_stage : deep π q := fun g h => ht g.2 ((stage_iff hs _ _).mp
    ((nested p hs).2.2.1 hm (lo h))).2

variable [hn : (part q).Normal]
include hq hi lo in
lemma front_onto : Function.Surjective (FreeGroup.lift (front q ∘ Covers.marking r b w u v)) := by
  obtain ⟨B,hB⟩ := bridge hs q hq hi lo
  have E : FreeGroup.lift (front q ∘ Covers.marking r b w u v) =
      B.out.comp (FreeGroup.lift (Bridge.images N r b w u v)) := by
    ext a : 1
    rw [FreeGroup.lift_apply_of,MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    exact (hB _).symm
  rw [E]
  exact B.onto.comp (prime_mark _ _ _ _ _ _)

omit hn in
include hq hi lo hπ ht hm hf in
lemma surjects : Function.Surjective (q.comp θ) := by
  obtain ⟨hH,hg⟩ := finite_stage hs q hq hi
  have hd := deep_stage hs q lo π ht hm
  have := normal q hq
  obtain ⟨t,_,hv⟩ := divide π q (front q) hq (ontoD q hq) hπ hd (eq_front q)
  let := Fintype.ofFinite H
  exact full_images _ _ _ _ t _ _ _ _ hf hv hg hd (approximate hs q hi)
    (front_onto hs q hq hi lo r b w u v)

end Local
end PadicBetti.Single
