module
public import Proofs.Necessity.Facet

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {ι : Type} [Fintype ι] {P F S : Set (ι → ℝ)}
  {x y z : ι → ℝ} {D : ℕ} {f : (ι → ℝ) →ₗ[ℝ] ℝ}

omit [Fintype ι] in
theorem face_poly (hp : Polytope P D) (hf : Face P F) : Polytope F D := by
  obtain ⟨V,rfl,hV⟩ := hp
  let T := V.filter (· ∈ F)
  refine ⟨T,Set.Subset.antisymm ?_ (convexHull_min (fun z hz => (mem_filter.mp hz).2) hf.2.1),
    fun z hz => hV z (mem_filter.mp hz).1⟩
  intro x hx
  exact hf.trim (convex_convexHull _ _) (convex_convexHull _ _) (subset_convexHull ℝ _)
    (fun z hz hz' => subset_convexHull ℝ (T:Set (ι → ℝ)) (mem_filter.mpr ⟨hz,hz'⟩))
    x (hf.2.2.subset hx) hx

theorem subface (hp : Polytope P D) {j : ℕ} (hj : j ≤ dim P) (hne : P.Nonempty) :
    ∃ F, Face P F ∧ dim F = j := by
  induction n : dim P using Nat.strong_induction_on generalizing P with
  | h n ih =>
    rcases hj.eq_or_lt with he|hl
    · exact ⟨P,⟨hne,hp.convex,IsExtreme.rfl⟩,he.symm⟩
    obtain ⟨F,hF,hd⟩ := facet hp hne (Nat.zero_lt_of_lt hl)
    obtain ⟨G,hG,e⟩ := ih (dim F) (by omega) (face_poly hp hF) (by omega) hF.1 rfl
    exact ⟨G,⟨hG.1,hG.2.1,hF.2.2.trans hG.2.2⟩,e⟩

theorem meets_up {m : ℕ → ℕ} {j : ℕ} (hp : Polytope P D) (hi : Indices m P)
    (hj : j ≤ Fintype.card ι) (hm : 0 < m j) (hf : Face P F) (hn : j ≤ dim F) :
    Meets F (m j) := by
  obtain ⟨G,hG,he⟩ := subface (face_poly hp hf) hn hf.1
  obtain ⟨u,hu,gu⟩ := (hi j hj _ hm).mpr dvd_rfl G
    ⟨hG.1,hG.2.1,hf.2.2.trans hG.2.2⟩ he
  exact ⟨u,affineSpan_mono ℝ hG.2.2.subset hu,gu⟩

end EhrhartCaps.Nec
