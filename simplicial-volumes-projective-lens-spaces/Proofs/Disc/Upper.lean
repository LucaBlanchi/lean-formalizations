module

public import Proofs.Disc.LiftBasis

/-! A single filling on the zero section suffices for every order divisible by p. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma disc_upper_mul (p : ℕ) [Fact p.Prime] :
    ∃ t : ℕ, ∀ s : ℕ, ∀ [NeZero s], discSupport (ZMod p) (p*s) ≤ t := by
  obtain ⟨z,h⟩ := fixed_fill p
  let w := (block (A:=ZMod p) 4).support.card
  refine ⟨p*3*w + z.support.card,?_⟩
  intro s _
  let r := p*s
  let u := spunCycle p s
  let v := push (radial r) (cylinder u) + push (axis r) z
  have g : DiscBasis v := by
    refine ⟨_,spun_basis p s,?_⟩
    have d : (radial r).comp (wall _ 0) = (axis r).comp (projectBase r) :=
      ContinuousMap.ext radial_zero
    have e : (radial r).comp (wall _ 1) = rim r := rfl
    unfold v
    rw [map_add,bd_push,bd_push,bd_cylinder u (spun_closed _ _),h s,map_sub,
      ←push_comp,←push_comp,e,d,push_comp,sub_add_cancel]
  apply (disc_support_le g).trans
  refine (card_add _ _).trans (Nat.add_le_add ((card_push _ _).trans ?_) (card_push _ _))
  apply le_trans _ (Nat.mul_le_mul_right w (spun_width p s))
  apply card_linear
  intro x
  rw [cylinder_cell]
  exact card_push _ _

lemma disc_uniform (p : ℕ) [Fact p.Prime] :
    ∃ t : ℕ, ∀ r : ℕ, ∀ [NeZero r], p ∣ r → discSupport (ZMod p) r ≤ t := by
  obtain ⟨t,h⟩ := disc_upper_mul p
  refine ⟨t,?_⟩
  rintro r _ ⟨s,rfl⟩
  have : NeZero s := ⟨by rintro rfl;exact NeZero.ne (p*0) (mul_zero _)⟩
  exact h s

lemma disc_gap (p : ℕ) [Fact p.Prime] :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ a ≥ N,
      (discSupport (ZMod p) (p^a) : ℝ) + η ≤ discMass ℤ_[p] (p^a) := by
  obtain ⟨t,h⟩ := disc_uniform p
  exact disc_gap_of_upper p t fun _ e => h _ (dvd_pow_self _ e.ne')

end CyclicBar.Geo
