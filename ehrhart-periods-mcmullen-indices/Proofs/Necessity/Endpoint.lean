module
public import Proofs.Necessity.Balance
public import Proofs.Necessity.Cell
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}
variable {D h d r k : ℕ}

variable {F : Set (ι → ℝ)}
omit [Fintype ι] in
theorem endpoint (hh : 0 < h) (hm : m ∈ s) (hw : w ∈ Pac V m s h D h) (w0 : w m = 0)
    (sub : ∀ i ∈ s.erase m, V i ∈ F) (ne : (s.erase m).Nonempty)
    (he : ∀ i ≠ m, Grid ((D:ℝ) • V i)) : Meets F h := by
  obtain ⟨b,g,l,eq⟩ := (packet_iff hm).mp hw
  obtain ⟨j,hj⟩ := ne
  let a := (l:ℝ) * D
  let v (i) := (h:ℝ)⁻¹ * (w i - if i = j then a else 0)
  have hn : (h:ℝ) ≠ 0 := by positivity
  have ht : ∑ i,v i = 1 := by
    simp [v,← mul_sum,sum_sub_distrib,eq,a,hn]
  have off (i) (_ : i ∈ univ) (hi : i ∉ (s.erase m:Set J)) : v i = 0 := by
    have e : i ≠ j := fun t => hi (t.symm ▸ hj)
    by_cases h : i = m
    · simp [v,h,w0,(mem_erase.mp hj).1.symm]
    simp [v,e,b.2.2 i (fun hi' => hi (mem_erase.mpr ⟨h,hi'⟩))]
  have e := affineCombination_mem_affineSpan_image ht off V
  rw [affineCombination_eq_linear_combination _ _ _ ht] at e
  have sub' : V '' (s.erase m:Set J) ⊆ F := Set.image_subset_iff.mpr fun i hi => sub i hi
  refine ⟨_,affineSpan_mono ℝ sub' e,?_⟩
  have gg : Grid (a • V j) := by
    intro i
    obtain ⟨u,hu⟩ := he j (mem_erase.mp hj).1 i
    exact ⟨l*u,by simp only [a,Pi.smul_apply,smul_eq_mul,Int.cast_mul] at hu ⊢;rw [mul_assoc,hu]⟩
  have elt (i) : (h:ℝ) • v i • V i = w i • V i - if i = j then a • V i else 0 := by
    rw [smul_smul,show (h:ℝ) * v i = w i - if i = j then a else 0 by
      unfold v;rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul],sub_smul,ite_smul,zero_smul]
  rw [smul_sum]
  simp only [elt,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  exact g.sub gg

theorem facet_meets (hm : ∀ i, m ≤ i) (hh : 0 < h) (hd : h < D)
    (gm : Grid ((h:ℝ) • V m)) (he : ∀ i ≠ m, Grid ((D:ℝ) • V i))
    (dim_eq : Fintype.card ι = d+1)
    (endp : Ends (diff D d (diff h 2 (liftNat (L (convexHull ℝ (Set.range V)))))))
    (hf : Face (convexHull ℝ (Set.range V)) F) (df : dim F = d) : Meets F h := by
  by_cases a : V m ∈ F
  · exact grid_meets a gm
  obtain ⟨s,hg,hms,hs,sub⟩ := top_cell hm dim_eq hf df a
  obtain ⟨w,hw,e⟩ := balance hm hh hd gm he dim_eq endp hg hms hs
  exact endpoint hh hms hw e sub (card_pos.mp (by rw [card_erase_of_mem hms];omega)) he

end EhrhartCaps.Nec
