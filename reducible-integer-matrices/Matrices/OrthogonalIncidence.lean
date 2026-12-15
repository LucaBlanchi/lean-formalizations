module

public import Matrices.OrthogonalBallBound
public import Matrices.IntegerHarmonic

@[expose] public section


namespace Matrices
open Finset
noncomputable section

/-- Counting vectors which admit a short primitive orthogonal vector. -/
theorem orthogonal_incidence_bound {n : ℕ} (hn : 2 ≤ n) {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hrR : r ≤ R)
    (V : Finset (Fin n → ℤ))
    (hv : ∀ v ∈ V, ‖euclideanIntVector v‖ ≤ R ∧
      ∃ w : Fin n → ℤ, PrimitiveVector w ∧ ‖euclideanIntVector w‖ ≤ r ∧ dotProduct w v = 0) :
    (V.card:ℝ) ≤ orthogonalBallCost n * (4*5^n) * R^(n-1) * r^(n-1) := by
  classical
  choose w hw using fun v : V => (hv v.val v.property).2
  let W := univ.image w
  have hW (z) (hz : z ∈ W) : PrimitiveVector z ∧ ‖euclideanIntVector z‖ ≤ r := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    exact ⟨(hw v).1,(hw v).2.1⟩
  let F (z : Fin n → ℤ) := (univ.filter (fun v : V => w v=z)).image Subtype.val
  have hF (z) (v) (hvF : v ∈ F z) : v ∈ V ∧ w ⟨v,by
      obtain ⟨u,_,rfl⟩ := mem_image.mp hvF
      exact u.property⟩=z := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hvF
    exact ⟨u.property,(mem_filter.mp hu).2⟩
  have hfiber (z) (hz : z ∈ W) : ((F z).card:ℝ) ≤
      orthogonalBallCost n * R^(n-1) / ‖euclideanIntVector z‖ := by
    refine primitive_orthogonal_ball_bound z (hW z hz).1 hR ((hW z hz).2.trans hrR) (F z) ?_
    intro v hmem
    obtain ⟨hv',he⟩ := hF z v hmem
    refine ⟨?_,(hv v hv').1⟩
    rw [← he]
    exact (hw ⟨v,hv'⟩).2.2
  have hsum : ∑ z ∈ W,(F z).card = V.card := by
    have he (z) : (F z).card=(univ.filter (fun v : V => w v=z)).card :=
      card_image_of_injective _ Subtype.val_injective
    simp only [he]
    simpa using sum_fiberwise_of_maps_to (s := (univ : Finset V)) (t := W)
      (fun v _ => mem_image_of_mem w (mem_univ v)) (fun _ => (1:ℕ))
  have hcost : 0 ≤ orthogonalBallCost n * R^(n-1) := by
    have hc := cellHeightCost_nonneg (n-1)
    unfold orthogonalBallCost
    positivity
  have hweighted := integer_harmonic_bound hn W hr (fun z hz => ⟨(hW z hz).1.ne_zero,(hW z hz).2⟩)
  have hh := sum_le_sum hfiber
  rw [← Nat.cast_sum,hsum] at hh
  calc
    (V.card:ℝ) ≤ ∑ z ∈ W,orthogonalBallCost n*R^(n-1)/‖euclideanIntVector z‖ := hh
    _ = (orthogonalBallCost n*R^(n-1))*(∑ z ∈ W,‖euclideanIntVector z‖⁻¹) := by
      simp only [div_eq_mul_inv,mul_sum]
    _ ≤ (orthogonalBallCost n*R^(n-1))*(4*5^n*r^(n-1)) :=
      mul_le_mul_of_nonneg_left hweighted hcost
    _ = _ := by ring

end
end Matrices
