module

public import Proofs.Geo.Descend
public import Proofs.Geo.Filtration

@[expose] public section

open scoped Simplicial
open Finset Module
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {m n d : ℕ}

/-- Cap products are unchanged when adding relative boundaries to a chain. -/
theorem cap_congr (A : X.Subcomplex) (c c' : Chains R X m)
    (h : (relations R A m).mkQ c = (relations R A m).mkQ c')
    (d : ℕ) (hd : d ≤ m) : cap A c d = cap A c' d := by
  apply LinearMap.ext
  intro a
  let q := m-d
  let b := classOf (d := q) R A
  let g : X _⦋m⦌ → ModBoundaries R A q := fun x => a.val (front d x) • b (back q x)
  let L := Finsupp.linearCombination R g
  have hz : relations R A m ≤ LinearMap.ker L := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
      have hh : back q x ∈ A.obj _ := A.map (segment q m (m-q)).op hx
      unfold g b
      rw [classOf_sub R A hh, smul_zero]
    · rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have ha : ∀ y, δ R a.val y = 0 := a.property
      have hb : ∀ y, δ R b y = 0 := classOf_closed _ _ _
      simp only [L, boundary, map_sum, map_smul, Finsupp.linearCombination_single, one_smul, g,
        leibniz a.val b _ (by unfold q; omega : d+q=m), ha, hb, zero_smul, smul_zero, zero_add]
  have hs := LinearMap.mem_ker.mp (hz ((Submodule.Quotient.eq _).mp h))
  rw [map_sub, sub_eq_zero] at hs
  unfold L at hs
  rw [lc_eval, lc_eval] at hs
  change (∑ j : c.support, (c j * a.val (front d j.val)) • b (back q j.val)) =
    ∑ j : c'.support, (c' j * a.val (front d j.val)) • b (back q j.val)
  simp only [mul_smul]
  exact hs

theorem represents (A : X.Subcomplex) (α : homology R A m) :
    RelativeCycle A (representative A α) ∧ (relations R A m).mkQ (representative A α) = α.val := by
  rw [← mem_cycles]
  exact Classical.choose_spec (Submodule.mem_map.mp α.property)

theorem capImage_eq (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (h : (relations R A m).mkQ c = α.val) (d : ℕ) (hd : d ≤ m) :
    capImage A α d = (cap A c d).range := by
  rw [capImage, cap_congr A _ c ((represents A α).2.trans h.symm) d hd]

theorem descends (A : X.Subcomplex) (α : homology R A m) (d : ℕ) (hd : d ≤ m) :
    ∃ f : Cohomology R X d →ₗ[R] homology R A (m-d),
      (∀ c : Chains R X m, (relations R A m).mkQ c = α.val →
        ∀ a : cocycles R X d, (f ((coboundaries R X d).mkQ a)).val = cap A c d a) ∧
      f.range.map (homology R A (m-d)).subtype = capImage A α d := by
  let f := capHom A _ (represents A α).1 d hd
  refine ⟨f, ?_, ?_⟩
  · intro c h a
    rw [cap_congr A c _ (h.trans (represents A α).2.symm) d hd]
    rfl
  · rw [← LinearMap.range_comp, ← LinearMap.range_comp_of_range_eq_top _
          (Submodule.range_mkQ (coboundaries R X d))]
    rfl

theorem capImage_finite (A : X.Subcomplex) (α : homology K A m) (d : ℕ) :
    FiniteDimensional K (capImage A α d) := by
  let c := representative A α
  apply Submodule.finiteDimensional_of_le (S₂ := (readBack A c (m-d)).range)
  exact LinearMap.range_comp_le_range _ _

theorem reduced (A : X.Subcomplex) (α : homology R A m) :
    ∃ c : Chains R X m, RelativeCycle A c ∧ (relations R A m).mkQ c = α.val ∧
      c.support.card = volume A α := by
  classical
  have h : volume A α ∈ { n | ∃ c : Chains R X m, RelativeCycle A c ∧
      (relations R A m).mkQ c = α.val ∧ (relativeSupport A c).card = n } :=
    Nat.sInf_mem ⟨_, representative A α, (represents A α).1, (represents A α).2, rfl⟩
  obtain ⟨c,hc,he,hv⟩ := h
  let z := c.filter (fun x => x ∉ A.obj _)
  have hz : c-z ∈ relations R A m := by
    apply Submodule.mem_sup_left
    nth_rw 1 [← Finsupp.sum_single (c-z)]
    refine Submodule.sum_mem _ (fun x hx => ?_)
    have hx' : x ∈ A.obj _ := by
      by_contra ht
      exact Finsupp.mem_support_iff.mp hx (by simp [z, ht])
    have hs : Finsupp.single x (1:R) ∈ subchains R A m :=
      Submodule.subset_span ⟨x, hx', rfl⟩
    simpa using Submodule.smul_mem (subchains R A m) ((c-z) x) hs
  refine ⟨z, ?_, ((Submodule.Quotient.eq _).mpr hz).symm.trans he, ?_⟩
  · rw [← mem_cycles]
    have := Submodule.sub_mem _ ((mem_cycles A c).mpr hc) (relations_le R A m hz)
    rwa [sub_sub_cancel] at this
  · rw [← hv, relativeSupport, Finsupp.support_filter]

theorem class_bound (A : X.Subcomplex) (α : homology K A m) (ε : ℕ) :
    total A α ε ≤ volume A α := by
  obtain ⟨c, hc, he, hv⟩ := reduced A α
  rw [← hv]
  refine le_trans (le_of_eq ?_) (bound A c hc ε)
  apply sum_congr rfl
  intro d hd
  rw [capImage_eq A α c he d (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1))]

end
end CapVolume
