module

public import Proofs.Cells
import Mathlib.Analysis.Convex.Combination

/-! A direct proof of quasi-polynomiality for rational polytopes.
Each difference limits another barycentric coordinate to a bounded interval.
The final cell is empty at all remaining heights. -/

@[expose] public section
namespace EhrhartCaps
open Finset
variable {ι J : Type} [Fintype ι]

theorem IsPolynomial.finsum {F : J → ℕ → ℚ} (h : ∀ i, IsPolynomial (F i)) (s : Finset J) :
    IsPolynomial (fun n => ∑ i ∈ s, F i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

namespace Pull

theorem poly_fibres {D : ℕ} (r : ℕ) [Fintype J] [LinearOrder J] {m : J} (hm : ∀ i, m ≤ i)
    {V : J → ι → ℝ} (hV : ∀ i, Grid ((D:ℝ) • V i))
    (h : ∀ n : ℕ, ∀ x ∈ points (convexHull ℝ (Set.range V)) n,
        ∃ v, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = (n:ℝ) ∧ bary V v = x) :
    IsPolynomial (fun n => L (convexHull ℝ (Set.range V)) (n*D+r)) := by
  classical
  let T := {s : Finset J // Good V s ∧ m ∈ s}
  let U (s : T) := Cell D V m s.val ∅
  have e : L (convexHull ℝ (Set.range V)) = fun n => ∑ s : T, ((U s n).ncard:ℚ) := by
    funext n
    have hu : points (convexHull ℝ (Set.range V)) n = ⋃ s : T, U s n := by
      ext x
      constructor
      · intro hx
        obtain ⟨v,hv,ht,he⟩ := h n x hx
        obtain ⟨s,hg,hms,w,hw,hw',hw''⟩ := Good.exists_active hm V n x hv ht he
        exact Set.mem_iUnion.mpr ⟨⟨s,hg,hms⟩,hx.1,w,⟨hw,hw',by simp⟩,hw''⟩
      · intro hx
        obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hx
        exact cell_sub m _ _ _ _ hs
    have hd : Pairwise fun i j : T => Disjoint (U i n) (U j n) := by
      intro i j hne
      rw [Set.disjoint_left]
      rintro x ⟨_,w,hw,he⟩ ⟨_,v,hv,hv'⟩
      have eq := i.property.1.unique j.property.1 hw.1 hv.1 (hv.2.1.trans hw.2.1.symm)
        (hv'.trans he.symm)
      subst v
      exact hne (Subtype.ext (Finset.ext fun k => (hw.1.2 k).trans (hv.1.2 k).symm))
    rw [L,hu,Set.ncard_iUnion_of_finite (fun _ => cell_finite _ _ _ _ _) hd, finsum_eq_sum_of_fintype,
      Nat.cast_sum]
  simp only [e]
  apply IsPolynomial.finsum (F:=fun s n => ((U s (n*D+r)).ncard:ℚ))
  intro s
  simpa [U] using cell_poly r s.property.1 s.property.2 hV ∅

end Pull

theorem residue_poly {D : ℕ} (r : ℕ) {P : Set (ι → ℝ)} (h : Polytope P D) : IsPolynomial (fun n => L P (n*D+r)) := by
  classical
  obtain ⟨V,rfl,hV⟩ := h
  rcases V.eq_empty_or_nonempty with h|h
  · subst V
    convert IsPolynomial.const 0 using 1
    ext; simp [L,points]
  let ord : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let m := (univ : Finset V).min' ⟨⟨h.choose,h.choose_spec⟩,mem_univ _⟩
  let W : V → ι → ℝ := Subtype.val
  have e : Set.range W = (V:Set (ι → ℝ)) := by ext; simp [W]
  rw [←e]
  refine Pull.poly_fibres (m:=m) r (fun i => min'_le _ _ (mem_univ i))
    (fun i => by simpa [W] using hV i.val i.property) ?_
  rintro n x ⟨_,y,hy,rfl⟩
  rw [e] at hy
  obtain ⟨w,hw,hw',hw''⟩ := Finset.mem_convexHull'.mp hy
  refine ⟨fun i => (n:ℝ) * w i, fun i => mul_nonneg (Nat.cast_nonneg _) (hw i i.property), ?_,?_⟩
  · rw [← mul_sum,Finset.sum_coe_sort,hw',mul_one]
  · simp only [Pull.bary,W,mul_smul,← smul_sum]
    rw [Finset.sum_coe_sort (f:=fun i => w i • i),hw'']

theorem integral_poly {P : Set (ι → ℝ)} (h : Polytope P 1) : IsPolynomial (L P) := by
  simpa using residue_poly 0 h

end EhrhartCaps
