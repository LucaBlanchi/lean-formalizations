module
public import Proofs.Necessity.Absorb

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {ι : Type} {P F S : Set (ι → ℝ)}
  {x y z : ι → ℝ} {D : ℕ} {f : (ι → ℝ) →ₗ[ℝ] ℝ}
  {u v : ι → ℝ} {a b : ℝ}

variable {J : Type} {V : J → ι → ℝ} {w : J → ℝ} {s : Finset J}

theorem Goes.total (hp : Convex ℝ P) (hx : x ∈ P) (h : ∀ i ∈ s, Goes P x (V i)) :
    Goes P x (∑ i ∈ s,V i) := by
  induction s using Finset.induction_on with
  | empty => simpa using goes hp hx hx
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).plus (ih (fun _ hj => h _ (mem_insert_of_mem hj))) hp

theorem positive_patch (hp : Convex ℝ P) (hv : ∀ i ∈ s, V i ∈ P)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∑ i ∈ s,w i = 1) (he : ∑ i ∈ s,w i • V i = x)
    {i : J} (hi : i ∈ s) (pos : 0 < w i) : V i ∈ patch P x := by
  have hx : x ∈ P := he ▸ hp.sum_mem hw ht hv
  let v (j) := w j • (V j-x)
  have h : ∑ j ∈ s,v j = 0 := by
    simp only [v,smul_sub,sum_sub_distrib,he,← sum_smul,ht,one_smul,sub_self]
  rw [← add_sum_erase _ _ hi,add_eq_zero_iff_neg_eq] at h
  have g : Goes P x (∑ j ∈ s.erase i, v j) :=
    Goes.total hp hx fun j hj => (goes hp hx (hv j (mem_of_mem_erase hj))).scale
      (hw j (mem_of_mem_erase hj))
  rw [← h,show -v i = w i • (x-V i) by simp [v,← smul_neg]] at g
  exact ⟨hv i hi,by simpa [inv_smul_smul₀ pos.ne'] using g.scale (inv_pos.mpr pos).le⟩

theorem subset_patch (hf : Face P F) (hx : x ∈ F) : patch P x ⊆ F := by
  rintro y ⟨hy,c,hc,g⟩
  have hz := g c hc.le le_rfl
  apply hf.2.2.left_mem_of_mem_openSegment hy hz hx
  refine ⟨c/(1+c),1/(1+c),by positivity,by positivity,by field_simp; ring,?_⟩
  ext i; simp; field_simp; ring

theorem positive_face (hf : Face P F) (hp : Convex ℝ P) (hx : x ∈ F)
    (hv : ∀ i ∈ s, V i ∈ P) (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∑ i ∈ s,w i = 1)
    (he : ∑ i ∈ s,w i • V i = x) {i : J} (hi : i ∈ s) (pos : 0 < w i) : V i ∈ F :=
  subset_patch hf hx (positive_patch hp hv hw ht he hi pos)

end EhrhartCaps.Nec
