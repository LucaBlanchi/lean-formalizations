module

public import Proofs.Twist
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid

variable {B R Q D : Type} [Group B] [Group R] [Group Q] [Group D]

/-- Every homomorphism to a finite group is trivial. -/
def Invisible (Q : Type) [Group Q] :=
  ∀ (D : Type) [Group D] [Finite D] (φ : Q →* D) (q : Q), φ q = 1

structure Input (B R Q : Type) [Group B] [Group R] [Group Q] where
  π : R →* Q
  onto : Function.Surjective π
  centerless : Function.Injective (MulAut.conj : Q →* MulAut Q)
  invisible : Invisible Q
  μ : B →* R
  ν : B →* R
  agree : ∀ b, π (μ b) = π (ν b)
  hits : ∀ r s, π r = π s → ∃ b, μ b = r ∧ ν b = s

lemma finite_index_all (h : Invisible Q) (K : Subgroup Q) [K.FiniteIndex] (q : Q) : q ∈ K := by
  have : Finite (Q ⧸ K.normalCore) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  exact K.normalCore_le ((QuotientGroup.eq_one_iff _).mp (h _ (QuotientGroup.mk' K.normalCore) q))

namespace Input

variable (I : Input B R Q)

lemma dense (K : Subgroup R) [K.FiniteIndex] (q : Q) : ∃ r ∈ K, I.π r = q := by
  have := Subgroup.FiniteIndex.map_of_surjective K I.onto
  exact finite_index_all I.invisible (K.map I.π) q

lemma μ_onto : Function.Surjective I.μ := by
  intro r; obtain ⟨b,hb,_⟩ := I.hits r r rfl; exact ⟨b,hb⟩
lemma ν_onto : Function.Surjective I.ν := by
  intro r; obtain ⟨b,_,hb⟩ := I.hits r r rfl; exact ⟨b,hb⟩

def left : Double B →* Double R := diagonal I.μ
def right (w : R) : Double B →* Double R := (twistHom w).comp (diagonal I.ν)
def pair (w : R) : Double B →* Double R × Double R := I.left.prod (I.right w)

lemma left_onto : Function.Surjective I.left := diagonal_onto _ I.μ_onto
lemma right_onto (w : R) : Function.Surjective (I.right w) :=
  (twist w).surjective.comp (diagonal_onto _ I.ν_onto)

def test (u : Q) : Double R →* Q :=
  Coprod.lift I.π ((MulAut.conj u).toMonoidHom.comp I.π)

@[simp] lemma test_left (u : Q) (x : R) : I.test u (Coprod.inl x) = I.π x := by
  rw [test,Coprod.lift_apply_inl]

@[simp] lemma test_right (u : Q) (x : R) :
    I.test u (Coprod.inr x) = MulAut.conj u (I.π x) := by
  rw [test,Coprod.lift_apply_inr]; rfl

lemma test_twist (u : Q) (w : R) (x : Double B) :
    I.test u (I.right w x) = I.test (I.π w * u) (I.left x) := by
  induction x using Coprod.induction_on with
  | inl t => simp [right,diagonal,left,I.agree]
  | inr t => simp [right,diagonal,left,I.agree,MulAut.conj_apply,mul_assoc]
  | mul _ _ h₁ h₂ => simp [h₁,h₂]

lemma relation (w : R) (x : Double B) :
    I.test 1 (I.right w x) = I.test (I.π w) (I.left x) := by
  simpa using I.test_twist 1 w x

lemma reverse_relation (w : R) (x : Double B) :
    I.test 1 (I.left x) = I.test (I.π w)⁻¹ (I.right w x) := by
  simpa using (I.test_twist (I.π w)⁻¹ w x).symm

end Input
end ProfiniteFibres
