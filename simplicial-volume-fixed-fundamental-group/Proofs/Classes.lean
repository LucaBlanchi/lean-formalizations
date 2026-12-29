module

public import Proofs.Independent
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

@[expose] public section

namespace DenseSpectrum

open groupCohomology

noncomputable section

abbrev trivialReal (G : Type) [Group G] := Rep.trivial ℝ G ℝ

variable {G : Type} [Group G]

def cochain (c : cocycles₂ (trivialReal G)) : G → G → ℝ := fun a b => c (a,b)

def columnSpace (G : Type) [Group G] : Submodule ℝ (H2 (trivialReal G)) where
  carrier := {z | ∃ c : cocycles₂ (trivialReal G), H2π _ c = z ∧ FiniteColumns (cochain c)}
  zero_mem' := by
    refine ⟨0,map_zero _,?_⟩
    intro y
    exact (Set.finite_singleton (0:ℝ)).subset (Set.range_subset_iff.mpr (fun _ => rfl))
  add_mem' := by
    rintro z w ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    refine ⟨a+b,map_add _ _ _,fun y => ?_⟩
    refine (((ha y).prod (hb y)).image (fun p => p.1 + p.2)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(cochain a x y, cochain b x y),⟨Set.mem_range_self x,Set.mem_range_self x⟩,rfl⟩
  smul_mem' := by
    rintro r z ⟨a,rfl,ha⟩
    refine ⟨r • a,map_smul _ _ _,fun y => ?_⟩
    refine ((ha y).image (fun z => r • z)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨cochain a x y,Set.mem_range_self x,rfl⟩

def integralClasses (G : Type) [Group G] : Set (H2 (trivialReal G)) :=
  {z | ∃ c : cocycles₂ (trivialReal G), H2π _ c = z ∧ cochain c ∈ weakIntegral G}

theorem integral_le (G : Type) [Group G] :
    Submodule.span ℝ (integralClasses G) ≤ columnSpace G := by
  apply Submodule.span_le.mpr
  rintro z ⟨c,rfl,hc⟩
  exact ⟨c,rfl,span_finite (Submodule.subset_span hc)⟩

theorem finite_rep (c : cocycles₂ (trivialReal G))
    (h : H2π _ c ∈ columnSpace G) :
    ∃ u : G → ℝ, FiniteColumns (cochain c - δ u) := by
  obtain ⟨d,hd,hf⟩ := h
  obtain ⟨u,hu⟩ := (H2π_eq_iff c d).mp hd.symm
  have he : cochain c - δ u = cochain d := by
    funext x y
    have hh := congrFun hu (x,y)
    rw [d₁₂_hom_apply, Pi.sub_apply] at hh
    change (u y : ℝ) - u (x*y) + u x = cochain c x y - cochain d x y at hh
    simp only [Pi.sub_apply, δ]
    linarith
  exact ⟨u,he.symm ▸ hf⟩

def realization (x : Path) : cocycles₂ (trivialReal compressed) :=
  ⟨fun p => induce (paths x) p.1 p.2, by
    apply (mem_cocycles₂_iff _).mpr
    intro g h j
    change induce (paths x) (g*h) j + induce (paths x) g h =
      induce (paths x) h j + induce (paths x) g (h*j)
    rw [add_comm, induce_cocycle, add_comm]⟩

theorem independent :
    LinearIndependent ℝ (fun x => (columnSpace compressed).mkQ (H2π _ (realization x))) := by
  apply linearIndependent_iff'.mpr
  intro s a he
  let c := ∑ x ∈ s, a x • realization x
  have hh : H2π _ c ∈ columnSpace compressed := by
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply]
    unfold c
    simp only [map_sum,map_smul]
    exact he
  obtain ⟨u,hu⟩ := finite_rep c hh
  have hc : cochain c = ∑ x ∈ s, a x • induce (paths x) := by
    funext g h
    change c.val (g,h) = _
    simp only [c, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply]
    rfl
  rw [hc] at hu
  exact obstruction s a u hu

theorem continuum :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧
      (∃ x y : G, Subgroup.closure ({x,y} : Set G) = ⊤) ∧
      ∃ c : (ℕ → Bool) → cocycles₂ (trivialReal G),
        (∀ x g h, |cochain (c x) g h| ≤ 234) ∧
        LinearIndependent ℝ (fun x => (columnSpace G).mkQ (H2π _ (c x))) ∧
        Submodule.span ℝ (integralClasses G) ≤ columnSpace G :=
  ⟨compressed,inferInstance,fg_compressed,two_gen,realization,fun _ => induce_bound _,independent,integral_le compressed⟩

end
end DenseSpectrum
