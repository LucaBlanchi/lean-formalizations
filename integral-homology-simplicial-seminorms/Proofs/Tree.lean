module

public import Proofs.Branches

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Monoid.CoprodI
open scoped Classical
noncomputable section

variable {ι E : Type} [Group E] {i j : ι}

theorem strip_word (x : Multiple ι E) (i : ι) :
    ∃ r : Words ι E, r.fstIdx ≠ some i ∧ x = inc i (proj i x) * r.prod := by
  simpa only [prod_word] using strip (Word.equiv x) i

theorem point_back (u : Words ι E) (i j : ι) (hu : u.fstIdx ≠ some i)
    (a : E) (hn : u.prod ≠ 1 ∨ j ≠ i) :
    proj j (inc i a * u.prod)⁻¹ = proj j u.prod⁻¹ := by
  by_cases ha : a = 1
  · simp [ha]
  rw [mul_inv_rev,← map_inv]
  simpa only [Word.prod_empty,mul_one] using proj_tail u j i hu a⁻¹ (inv_ne_one.mpr ha)
    Word.empty (by simp [Word.empty,Word.fstIdx]) hn

theorem dichotomy (x y : Multiple ι E) (h : x ∉ (inc i).range ∨ j ≠ i) :
    proj i y = proj i x ∨ proj j (x⁻¹*y) = proj j x⁻¹ := by
  by_cases he : proj i y = proj i x
  · exact .inl he
  right
  obtain ⟨u,hu,hx⟩ := strip_word x i
  obtain ⟨v,hv,hy⟩ := strip_word y i
  have hn : u.prod ≠ 1 ∨ j ≠ i := h.imp (fun h₀ e => h₀ ⟨_,(by rw [e,mul_one] at hx; exact hx.symm)⟩) id
  have ha : (proj i x)⁻¹ * proj i y ≠ 1 := fun e => he (inv_mul_eq_one.mp e).symm
  have hl := proj_tail u j i hu _ ha v hv hn
  conv => lhs;rw [hx,hy,mul_inv_rev,← map_inv,mul_assoc,← mul_assoc (inc i _),← map_mul]
  conv => rhs;rw [hx,point_back u i j hu _ hn]
  exact hl

abbrev Vertex (ι E : Type) [Group E] := Σ i : ι, Multiple ι E ⧸ (inc i).range

def vertex (i : ι) (a : Multiple ι E) : Vertex ι E := ⟨i,↑a⟩

def repr (v : Vertex ι E) : Multiple ι E := Quotient.out v.2

theorem vertex_repr (v : Vertex ι E) : vertex v.1 (repr v) = v :=
  congrArg (Sigma.mk v.1) (QuotientGroup.out_eq' v.2)

def view (v : Vertex ι E) (a : Multiple ι E) : E := proj v.1 ((repr v)⁻¹ * a)

theorem side (v u : Vertex ι E) (hne : v ≠ u) :
    ∃ a b, ∀ z, view v z = a ∨ view u z = b := by
  let x := (repr v)⁻¹ * repr u
  have hh : x ∉ (inc v.1).range ∨ u.1 ≠ v.1 := by
    by_cases h : u.1 = v.1
    · left
      apply mt (fun hm => ?_) hne
      have he : vertex v.1 (repr v) = vertex v.1 (repr u) :=
        congrArg (Sigma.mk v.1) (QuotientGroup.eq.mpr hm)
      exact (vertex_repr v).symm.trans (he.trans (by rw [← h,vertex_repr]))
    exact .inr h
  refine ⟨proj v.1 x,proj u.1 x⁻¹,fun z => ?_⟩
  have e := dichotomy x ((repr v)⁻¹*z) hh
  have he : x⁻¹*((repr v)⁻¹*z) = (repr u)⁻¹*z := by unfold x;group
  rw [he] at e
  exact e

theorem unique_view {n : ℕ} (hn : 3 ≤ n) {t : Fin n → Multiple ι E} {u v : Vertex ι E}
    (hu : Function.Injective (view u ∘ t)) (hv : Function.Injective (view v ∘ t)) : u = v := by
  by_contra he
  obtain ⟨a,b,h⟩ := side u v he
  by_cases ha : ∃ i, view u (t i) = a
  · obtain ⟨i,hi⟩ := ha
    obtain ⟨j,k,hj,hk,hjk⟩ := avoid_two [i] (by simp;omega)
    have h' (l) (hl : l ∉ [i]) : view v (t l) = b :=
      (h _).resolve_left (fun h => hl (by simp [hu (h.trans hi.symm)]))
    exact hjk (hv ((h' j hj).trans (h' k hk).symm))
  push Not at ha
  obtain ⟨j,k,_,_,hjk⟩ := avoid_two ([] : List (Fin n)) (by simp;omega)
  exact hjk (hv (((h _).resolve_left (ha j)).trans ((h _).resolve_left (ha k)).symm))

end
end ZeroSeminorm.Diagonal
