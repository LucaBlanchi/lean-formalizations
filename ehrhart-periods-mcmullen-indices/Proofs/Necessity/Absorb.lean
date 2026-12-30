module
public import Proofs.Necessity.Directions

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {ι : Type} {P F S : Set (ι → ℝ)}
  {x y z : ι → ℝ} {D : ℕ} {f : (ι → ℝ) →ₗ[ℝ] ℝ}
  {u v : ι → ℝ} {a b : ℝ}

def patch (P : Set (ι → ℝ)) (x : ι → ℝ) := {y ∈ P | Goes P x (x-y)}

theorem inside (hp : Convex ℝ P) (hx : x ∈ P) : x ∈ patch P x :=
  ⟨hx,goes hp hx hx⟩

theorem patch_face (hp : Convex ℝ P) (hx : x ∈ P) : Face P (patch P x) := by
  refine ⟨⟨x,inside hp hx⟩,?_,⟨fun _ h => h.1,?_⟩⟩
  · intro y hy z hz a b ha hb ht
    refine ⟨hp hy.1 hz.1 ha hb ht,?_⟩
    convert (hy.2.scale ha).plus (hz.2.scale hb) hp using 1
    ext i; simp; linear_combination -(x i) * ht
  rintro y hy z hz _ ⟨_,hg⟩ ⟨a,b,ha,hb,ht,rfl⟩
  refine ⟨hy,?_⟩
  have e : x - (a • y + b • z) + b • (z-x) = a • (x-y) := by
    ext i; simp; linear_combination -(x i) * ht
  have h := hg.plus ((goes hp hx hz).scale hb.le) hp
  rw [e] at h
  simpa [inv_smul_smul₀ ha.ne'] using h.scale (inv_pos.mpr ha).le

theorem span_patch (hp : Convex ℝ P) (hx : x ∈ P)
    (hy : y ∈ affineSpan ℝ (patch P x)) : y-x ∈ dirs hp hx := by
  have hh : vectorSpan ℝ (patch P x) ≤ dirs hp hx := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (inside hp hx),Submodule.span_le]
    rintro _ ⟨u,hu,rfl⟩
    change u - x ∈ dirs hp hx
    exact ⟨goes hp hx hu.1,by rw [neg_sub];exact hu.2⟩
  exact hh (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hy
    (subset_affineSpan ℝ _ (inside hp hx)))

theorem in_patch (hp : Convex ℝ P) (hx : x ∈ P)
    (hy : y ∈ affineSpan ℝ (patch P x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → t ≤ c → x + t • (y-x) ∈ patch P x := by
  have dy := span_patch hp hx hy
  obtain ⟨c,hc,g⟩ := dy.1
  refine ⟨c,hc,fun t ht he => ⟨g t ht he,?_⟩⟩
  rw [sub_add_cancel_left,← smul_neg]
  exact dy.2.scale ht

end EhrhartCaps.Nec
