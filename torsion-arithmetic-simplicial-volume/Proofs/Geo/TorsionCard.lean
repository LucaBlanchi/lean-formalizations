module

public import Proofs.Geo.Fronts

/-! Injecting torsion classes into the finite quotient of the selected lattice. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Front

open BoundaryMinors

open Profile

abbrev Tor (X : SSet.{u}) (d : ℕ) :=
  {x : Cohomology ℤ X d // ∃ r : ℤ, r ≠ 0 ∧ r • x = 0}

abbrev rational (z : Chains ℤ X m) := change (Int.castRingHom ℚ) z

lemma same_support (z : Chains ℤ X m) : (rational z).support = z.support := by
  ext;simp [rational]

variable {z : Chains ℤ X m}

lemma eval_injective (hz : RelativeCycle A z) (u : Detects A z) (p : d ≤ m)
    (a : cocycles ℤ X d) (f : X _⦋d⦌ → ℤ) (e : f ∈ exacts ℤ X d)
    (w : eval (rational z).support a.val = eval (rational z).support f) : cl a = 0 := by
  let b : cocycles ℤ X d := ⟨f,exacts_le _ _ _ e⟩
  have t := LinearMap.mem_ker.mp (cap_kills_exacts A z hz d p (show b ∈ _ from e))
  have g : word z d a = word z d b := by
    funext j
    have q : j.val ∈ (rational z).support := by rw [same_support];exact j.property
    exact congrArg (z j * ·) (congrFun w ⟨j.val,q⟩)
  apply (cl_zero a).mpr
  apply u _ p
  rw [cap,LinearMap.comp_apply,g]
  exact t

lemma torsion_card [DecidableEq J] (hz : RelativeCycle A z) (u : Detects A z) (p : d ≤ m)
    {B : Matrix (rational z).support J ℤ} (e : Incidence (rational z).support d B)
    (s : Fin n → (rational z).support) (c : J → Option (Fin n)) (h : (minor B s c).det ≠ 0)
    (v : ¬ feasible B 0 (n+1)) :
    Finite (Tor X d) ∧ Nat.card (Tor X d) ≤ (slots d)^n := by
  let S := (rational z).support
  let D := minor B s c
  choose a ha using fun i : Tor X d => cl_onto i.val
  let f (i : Tor X d) := D.mulVecLin.range.mkQ (eval S (a i).val ∘ s)
  have g : Function.Injective f := by
    intro i j w
    have t : eval S (a i).val ∘ s - eval S (a j).val ∘ s ∈ D.mulVecLin.range :=
      (Submodule.Quotient.eq _).mp w
    let x := a i - a j
    obtain ⟨k,g,b⟩ := i.property
    obtain ⟨l,r,y⟩ := j.property
    have m : (k*l) • x.val ∈ exacts ℤ X d := by
      apply (cl_zero ((k*l) • x)).mp
      change cl ((k*l) • (a i-a j)) = _
      unfold cl at ha ⊢
      rw [map_smul,map_sub,ha,ha,smul_sub,mul_smul,smul_comm k l,b,mul_smul,y,smul_zero,
        smul_zero,sub_zero]
    obtain ⟨u',t'⟩ := (e.exacts _).mp ⟨_,m,rfl⟩
    have q : ∃ w, eval S x.val = B *ᵥ w := by
      by_cases sr : Nonempty S
      · exact drop h v _ (k*l) (mul_ne_zero g r) _ t' t
      let := not_nonempty_iff.mp sr
      exact ⟨0,funext fun i => isEmptyElim i⟩
    obtain ⟨z,hz',eq⟩ := (e.exacts _).mpr q
    have l := eval_injective hz u p x z hz' eq.symm
    unfold x cl at l
    unfold cl at ha
    rw [map_sub,ha,ha,sub_eq_zero] at l
    exact Subtype.ext l
  let t := finite_lattice D h
  have q := Finite.of_injective _ g
  refine ⟨q,(Nat.card_le_card_of_injective f g).trans ?_⟩
  rw [show Nat.card (Lattice D) = _ from index D h]
  exact incident_bound e s c

end Front

end CapVolume
