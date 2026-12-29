module

public import Proofs.FaceOrth
public import Proofs.Weighted
public import Proofs.TestSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Metric eigenvectors are the query differences and their sign twists. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {S T : Finset (Fin n)} {g f : Vec (Label n h)} {B : End (Label n h)}


inductive price (b : ℕ) (z : ℝ) : Vec (Label n h) → ℝ → Prop
 | low {U k v} (hv : Face U k v) : price b z v (responseAt b z k)
 | high {U k v} (hv : Face U k v) : price b z (flip v) (responseAt b z k)⁻¹

def W (b : ℕ) (z : ℝ) : Submodule ℝ (Vec (Label n h)) := visible (price b z)
theorem price_coherent : CoherentFamily (price (n:=n) (h:=h) b z) := by
  intro x a y t hx hy
  cases hx with
  | @low S j g hg =>
    cases hy with
    | @low T l f hf =>
      by_cases he : j=l
      · exact Or.inl (by rw [he])
      exact Or.inr (hg.ortho hf he)
    | high hf => exact Or.inr (hg.cross hf)
  | @high S j g hg =>
    cases hy with
    | low hf => exact Or.inr ((dot_comm _ _).trans (hf.cross hg))
    | @high T l f hf =>
      by_cases he : j=l
      · exact Or.inl (by rw [he])
      right
      rw [flip_dot,twice,hg.ortho hf he]

def Acts (b : ℕ) (z : ℝ) (B : End (Label n h)) :=
  ∀ x c, price b z x c → B x = c • x

theorem spectrum (b n h : ℕ) (z : ℝ) :
    ∃ B : End (Label n h), self B ∧ (∀ x, B x ∈ W b z) ∧ Acts b z B :=
  weighted price_coherent

theorem positive_range {X : Type} [Fintype X] {D : End X} (hd : self D)
    (ht : ∀ x, D x ∈ good D) (v : Vec X) : 0 ≤ dot (D v) v := by
  apply spectral_test hd
  intro w l hl hw
  have he := ht w w l hl hw
  rw [hw,scale_right] at he
  have hz : w=0 := by
    by_contra hn
    exact dot_ne hn ((mul_eq_zero.mp he).resolve_left hl.ne)
  simp [hz]

theorem metric_positive (hs : self B) (hB : Acts b z B) (hr : ∀ x,B x ∈ W b z)
    (hb : 0 < b) (hz : 0 < z) (hz' : z ≤ 1) (v : Vec (Label n h)) :
    0 ≤ dot (B v) v := by
  apply positive_range hs _ v
  have hu : W (n:=n) (h:=h) b z ≤ good B := by
    refine Submodule.span_le.mpr ?_
    rintro u ⟨c,hc⟩ x l hl hx
    have cp : 0 < c := by
      cases hc with
      | low h => exact (response_bounds hb hz hz').1
      | high h => exact inv_pos.mpr (response_bounds hb hz hz').1
    have h := hs x u
    rw [hx,hB u c hc,dot_scale,scale_right] at h
    exact (mul_eq_zero.mp (show (l-c) * dot x u = 0 by rw [sub_mul,h,sub_self])).resolve_left
      (ne_of_lt (by linarith))
  exact fun x => hu (hr x)

theorem Face.lower (hg : Face S j g) (hB : Acts b z B) : B g = responseAt b z j • g :=
  hB _ _ (.low hg)
theorem Face.high (hg : Face S j g) (hB : Acts b z B) : B (flip g) = (responseAt b z j)⁻¹ • flip g :=
  hB _ _ (.high hg)

theorem Face.inside (hg : Face S j g) (b : ℕ) (z : ℝ) : g ∈ W b z ∧ flip g ∈ W b z :=
  ⟨Submodule.subset_span ⟨_,price.low hg⟩,Submodule.subset_span ⟨_,price.high hg⟩⟩

end DirectProduct.Layers
