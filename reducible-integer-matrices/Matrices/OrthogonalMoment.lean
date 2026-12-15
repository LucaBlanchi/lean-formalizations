module

public import Matrices.OrthogonalTail
public import Matrices.TailMoment
public import Matrices.LineSieve

@[expose] public section


namespace Matrices
open Real Finset
noncomputable section

def orthogonalTailExponent (n : ℕ) := ((n-1:ℕ):ℝ)/((n-2:ℕ):ℝ)

theorem orthogonalTailExponent_gt_one {n : ℕ} (hn : 3 ≤ n) :
    1 < orthogonalTailExponent n := by
  have hd : (0:ℝ) < (n-2:ℕ) := by exact_mod_cast (show 0<n-2 by omega)
  unfold orthogonalTailExponent
  apply (one_lt_div hd).mpr
  exact_mod_cast (show n-2<n-1 by omega)

def orthogonalMomentCost (n : ℕ) :=
  5^n + orthogonalTailCost n / (orthogonalTailExponent n-1)

theorem orthogonal_moment_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 1 ≤ R)
    (V : Finset (Fin n → ℤ))
    (hv : ∀ v ∈ V, PrimitiveVector v ∧ ‖euclideanIntVector v‖ ≤ 2*R) :
    ∑ v ∈ V, orthogonalLastMinimum v ≤
      orthogonalMomentCost n * R^n * R^(((n-1:ℕ):ℝ)⁻¹) := by
  classical
  let ρ := R^(((n-1:ℕ):ℝ)⁻¹)
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hρ : 0 < ρ := rpow_pos_of_pos hp _
  let f (v : V) := orthogonalLastMinimum v.val / ρ
  have ht (s : ℝ) (hs : 1 ≤ s) : ((univ.filter (fun v : V => s < f v)).card:ℝ) ≤
      (orthogonalTailCost n * R^n)*s^(-orthogonalTailExponent n) := by
    let F := univ.filter (fun v : V => s < f v)
    have he : F.image Subtype.val = V.filter (fun v => s < orthogonalLastMinimum v / ρ) := by
      ext v
      simp only [mem_image,mem_filter,mem_univ,true_and,F,f]
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u.property,hu⟩
      · rintro ⟨hv',hs'⟩
        exact ⟨⟨v,hv'⟩,hs',rfl⟩
    have hc : F.card=(V.filter (fun v => s < orthogonalLastMinimum v / ρ)).card := by
      rw [← he,card_image_of_injective _ Subtype.val_injective]
    rw [show (univ.filter (fun v : V => s < f v))=F from rfl,hc]
    have hb := orthogonal_tail_bound hn hR hs (V.filter (fun v => s < orthogonalLastMinimum v / ρ)) (by
      intro v hm
      obtain ⟨hm,hs'⟩ := mem_filter.mp hm
      exact ⟨(hv v hm).1,(hv v hm).2,((lt_div_iff₀ hρ).mp hs').le⟩)
    simpa only [orthogonalTailExponent,neg_div] using hb
  have hm := finite_tail_moment f (orthogonalTailExponent_gt_one hn) ht
  have hc := int_vector_shell_card hR V (fun v hm => (hv v hm).2)
  rw [Fintype.card_coe] at hm
  have hsum : ∑ v : V,f v = (∑ v ∈ V,orthogonalLastMinimum v)/ρ := by
    rw [Finset.sum_coe_sort_eq_attach]
    dsimp only [f]
    rw [← Finset.sum_div]
    exact congrArg (fun z : ℝ => z/ρ) (Finset.sum_attach V orthogonalLastMinimum)
  rw [hsum] at hm
  have hb : (∑ v ∈ V,orthogonalLastMinimum v)/ρ ≤ orthogonalMomentCost n*R^n := by
    refine hm.trans ?_
    rw [mul_pow] at hc
    unfold orthogonalMomentCost
    calc
      _ ≤ 5^n*R^n + (orthogonalTailCost n*R^n)/(orthogonalTailExponent n-1) := add_le_add_left hc _
      _ = _ := by ring
  exact (div_le_iff₀ hρ).mp hb

end
end Matrices
