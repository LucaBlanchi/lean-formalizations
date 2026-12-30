module

public import Proofs.Geo.Spectral

/-! Adjoining an isolated pivot to a diagonal presentation. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Spectrum

lemma enlarge {D E : Matrix I J ℚ_[p]} {z : L → ℚ_[p]} (s : Smith E z)
    (i : I) (j : J) (A : Matrix I I ℚ_[p]) (B : Matrix J J ℚ_[p])
    (a : Small A) (b : Small B) (e : A * D * B = E)
    (f : ∀ x, (A * D) x j = 0) (g : ∀ y, (D * B) i y = 0)
    (u : I → ℚ_[p]) (v : J → ℚ_[p]) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1)
    (add : ∀ x y, D x y = u x * (D i j * v y) + E x y) :
    Smith D (Sum.elim (fun _ : Unit => D i j) z) := by
  obtain ⟨⟨U,V,h,k,t⟩,⟨W,T,h',k',t'⟩⟩ := s
  constructor
  · let U' : Matrix (Unit ⊕ L) I ℚ_[p] := Matrix.of (Sum.elim (fun _ => (1 : Matrix I I ℚ_[p]) i)
      (U * A))
    let V' : Matrix J (Unit ⊕ L) ℚ_[p] := Matrix.of (fun y => Sum.elim
      (fun _ => (1 : Matrix J J ℚ_[p]) y j) ((B * V) y))
    refine ⟨U',V',?_,?_,?_⟩
    · rintro (_|x) y
      · exact small_one _ _
      exact h.mul a x y
    · rintro x (_|y)
      · exact small_one _ _
      exact b.mul k x y
    have d (y : J) : (U' * D) (.inl ()) y = D i y := by
      change ((1 : Matrix I I ℚ_[p]) * D) i y = _
      rw [Matrix.one_mul]
    have w (x : L) (y : J) : (U' * D) (.inr x) y = (U * A * D) x y := rfl
    rintro (⟨⟩|x) (⟨⟩|y)
    · rw [mul_apply];simp [d,V',one_apply]
    · rw [mul_apply];simp only [d]
      change (D * (B * V)) i y = _
      rw [←Matrix.mul_assoc,mul_apply];simp [g]
    · rw [mul_apply];simp only [w]
      change (U * A * D * (1 : Matrix J J ℚ_[p])) x j = _
      rw [Matrix.mul_one,Matrix.mul_assoc,mul_apply];simp [f]
    rw [mul_apply];simp only [w]
    change (U * A * D * (B * V)) x y = _
    rw [show U * A * D * (B * V) = U * E * V by rw [←e];simp only [Matrix.mul_assoc],t]
    simp
  let W' : Matrix I (Unit ⊕ L) ℚ_[p] := Matrix.of fun x => Sum.elim (fun _ => u x) (W x)
  let T' : Matrix (Unit ⊕ L) J ℚ_[p] := Matrix.of (Sum.elim (fun _ => v) T)
  refine ⟨W',T',?_,?_,?_⟩
  · rintro x (_|y)
    · exact hu x
    exact h' x y
  · rintro (_|x) y
    · exact hv y
    exact k' x y
  intro x y
  rw [Fintype.sum_sum_type,add x y,t']
  simp [W',T'];rfl

end Spectrum

end CapVolume
