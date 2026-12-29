module

public import Proofs.OrbitCover
public import Proofs.DoubleMean
public import Proofs.FPS

@[expose] public section

namespace ZeroSeminorm
namespace Bar

noncomputable section

open Digits Cardinal

universe u v w y
variable {G : Type u} [Group G] {P : Type v} [Group P] {X : Type w} [MulAction P X]
  {H : Type y} [Group H] {n : ℕ}

theorem orbit_map (free : ∀ x : X, Function.Injective fun g : P => g • x) :
    ∃ p : X → P, ∀ g : P, ∀ x, p (g • x) = g * p x := by
  let q := Quotient.mk (MulAction.orbitRel P X)
  have he (x : X) : ∃ g : P, g • (q x).out = x :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
      (Quotient.exact (Quotient.out_eq (q x)).symm))
  choose p hp using he
  refine ⟨p,fun g x => ?_⟩
  have hh : q (g • x) = q x := Quotient.sound
    (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩))
  have hg := hp (g • x)
  rw [hh] at hg
  exact free (q x).out (hg.trans (by dsimp only; rw [mul_smul,hp]))

theorem free_large [Countable P] [Nonempty X]
    (free : ∀ x : X, Function.Injective fun g : P => g • x)
    (d : CoverData (Orbit.bd P X n)) (mz : Deflation P n) : Large (HBound FTwo n) := by
  obtain ⟨p,hp⟩ := orbit_map free
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨S,_,_,_,hs⟩ := free_retract P n mz
  exact (Orbit.orbit_cover a p hp n d).transfer S hs.injective

theorem quot_large (π : G →* FTwo) (surj : Function.Surjective π)
    (h : Large (HBound FTwo n)) : Large (HBound G n) := by
  let s := FreeGroup.lift (fun b : Bool => Function.surjInv surj (FreeGroup.of b))
  have hs : π.comp s = MonoidHom.id FTwo := by
    refine FreeGroup.ext_hom _ _ (fun b => ?_)
    rw [MonoidHom.comp_apply]
    unfold s
    rw [FreeGroup.lift_apply_of]
    exact Function.rightInverse_surjInv surj _
  have hr : Function.LeftInverse π s := fun x => DFunLike.congr_fun hs x
  exact h.transfer ((pull π).lift n) (pull_retract π s hr n).injective

/-- All conclusions in the manuscript refer to actual unreduced bar cohomology. -/
def Conclusion (G : Type*) [Group G] (n : ℕ) : Prop :=
  𝔠 ≤ Module.rank ℝ (nullSpace (HBound G n)) ∧ ¬ T2Space (HBound G n) ∧
  (Countable G → Module.rank ℝ (nullSpace (HBound G n)) = 𝔠)

theorem conclusion (h : Large (HBound G n)) : Conclusion G n := by
  obtain ⟨hl,ht⟩ := h.dimensional
  refine ⟨hl,ht,fun hG => le_antisymm ?_ hl⟩
  exact countable_bound _ _

theorem conclusion_quotient [Countable P] [Nonempty X]
    (free : ∀ x : X, Function.Injective fun g : P => g • x)
    (d : CoverData (Orbit.bd P X n)) (mz : Deflation P n)
    (π : G →* FTwo) (surj : Function.Surjective π) : Conclusion G n :=
  conclusion (quot_large π surj (free_large free d mz))

theorem conclusion_embedded [Countable P] [Nonempty X]
    (free : ∀ x : X, Function.Injective fun g : P => g • x)
    (d : CoverData (Orbit.bd P X n)) (mz : Deflation P n)
    (π : H →* FTwo) (surj : Function.Surjective π) (φ : H →* G)
    (fps : FPS φ n) : Conclusion G n :=
  conclusion (fps_transfer φ n fps (quot_large π surj (free_large free d mz)))

end
end Bar
end ZeroSeminorm
