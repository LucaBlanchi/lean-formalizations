module

public import Proofs.CubeCover
public import Proofs.FreeFamily

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
open ProfiniteFibres.Dilation ProfiniteFibres.Affine
variable {A : Type} [CommGroup A] {j : RankFour →* A} {m : ℕ}

open Machine
lemma similar_of_blocks {P B : Type} [Group P] [Group B] {δ : Torus →* MulAut A}
    (hd : Scales δ) (h : Localized j) {r : MulAut RankFour →* MulAut A}
    (hr : ∀ u x, r u (j x) = j (u x)) (p : P →* B) (t : P →* Torus)
    {φ : ℕ → B →* MulAut RankFour} (hφ : Blocks φ) (i : ℕ) :
    Similar j (act hd r p t (φ i)) t := by
  intro m _ hm v hv b
  obtain ⟨L,R,hL,hR,he⟩ := hφ i (p b)
  constructor
  · intro a c
    let f := planeForm v Sum.inl
    have hu : ∀ x y, f.B (r (φ i (p b)) (j x)) (r (φ i (p b)) (j y)) = f.B (j x) (j y) := by
      intro x y; unfold f; rw [hr,hr,first_val hv,first_val hv,he]
      exact congrArg (fun z : ℤ => (z:ZMod m)) (hL x.1 y.1)
    rw [act_apply,act_apply,scaling _ hm hd,f.extend h hm _ hu]
  intro a c
  let f := planeForm v Sum.inr
  have hu : ∀ x y, f.B (r (φ i (p b)) (j x)) (r (φ i (p b)) (j y)) = f.B (j x) (j y) := by
    intro x y; unfold f; rw [hr,hr,second_val hv,second_val hv,he]
    exact congrArg (fun z : ℤ => (z:ZMod m)) (hR x.2 y.2)
  rw [act_apply,act_apply,scaling _ hm hd,f.extend h hm _ hu]

end Chains
end ProfiniteFibres.Ordinary
