module
public import Proofs.Necessity.Union
public import Proofs.Necessity.Support
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}

omit [Fintype ι] in
theorem early (pos : 0 < w i) (nn : ∀ j < i, 0 ≤ w j) : Better w := by
  rcases better_alt w (by intro h; simp [h] at pos) with ht|⟨j,hj,h0⟩
  · exact ht
  exfalso
  rcases lt_trichotomy j i with lt|rfl|gt
  · exact hj.not_ge (neg_nonpos.mpr (nn j lt))
  · exact hj.not_ge (neg_nonpos.mpr pos.le)
  · exact pos.ne' (by simpa using (h0 i gt).symm)

omit [Fintype ι] in
theorem exclude (hg : Good V s) (ne : s.Nonempty)
    {i : J} (before : ∀ j ∈ s, i < j)
    (hy : V i ∈ patch (convexHull ℝ (Set.range V)) (∑ j ∈ s,(s.card:ℝ)⁻¹ • V j)) : False := by
  obtain ⟨_,c,hc,g⟩ := hy
  obtain ⟨v,hv,ht,he⟩ := weights (g c hc.le le_rfl)
  let w (j) := if j ∈ s then (s.card:ℝ)⁻¹ else 0
  have hn : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr ne
  have hw : ∑ j,w j = 1 := by simp [w,hn.ne']
  have bw : bary V w = ∑ j ∈ s,(s.card:ℝ)⁻¹ • V j := by simp [w,bary,ite_smul]
  let d (j) := v j + (if i = j then c else 0) - (1+c)*w j
  have hd (j) (hj : j ∉ s) : 0 ≤ d j := by
    simp only [d,w,ite_eq_right hj,mul_zero,sub_zero]
    exact add_nonneg (hv _) (by split <;> linarith)
  apply hg d _ _ hd
  · apply early (i:=i)
    · have h : i ∉ s := fun t => (before i t).false
      simpa [d,w,h] using add_pos_of_nonneg_of_pos (hv i) hc
    exact fun j hj => hd j (fun t => (before j t).not_ge hj.le)
  · simp [d,sum_sub_distrib,sum_add_distrib,← mul_sum,hw,ht]
  · have hh : bary V d = bary V v + c • V i - (1+c) • bary V w := by
      simp [d,bary,sub_smul,add_smul,sum_sub_distrib,sum_add_distrib,ite_smul,mul_smul,smul_sum]
    rw [hh,bw,he,add_smul,one_smul,smul_sub]
    abel

end EhrhartCaps.Nec
