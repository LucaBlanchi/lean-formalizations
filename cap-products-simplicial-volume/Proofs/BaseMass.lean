module

public import Proofs.BaseCycle

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open scoped ENNReal
open MeasureTheory
namespace Deck
variable {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
  {μ : Measure Ω} {G : Deck A Γ D}


namespace Crossed

def liftBase (Ω : Type u) [MeasurableSpace Ω] : Chains ℤ X m →ₗ[ℤ] Ch (SimpleFunc Ω ℤ) X m :=
  (Finsupp.mapRange.addMonoidHom constant).toIntLinearMap

theorem single_base (Ω : Type u) [MeasurableSpace Ω] (x : X _⦋m⦌) (z : ℤ) :
    liftBase Ω (Finsupp.single x z) = Finsupp.single x (constant z) :=
  Finsupp.mapRange_single (hf := constant.map_zero)

theorem base_edge (Ω : Type u) [MeasurableSpace Ω] (x : X _⦋n+1⦌) (z : ℤ) :
    liftBase Ω (z • boundary ℤ x) = edge x (constant z) := by
  unfold boundary edge
  rw [smul_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_comm z,map_zsmul,Finsupp.smul_single,smul_eq_mul,mul_one,single_base]

variable (P : G.Crossed μ)

theorem base_cycle (b : Chains ℤ X m) (hb : G.BaseCycle b) :
    P.isCycle (liftBase Ω b) := by
  cases m with
  | zero => trivial
  | succ n =>
    have hh : subchains ℤ A n ⊔
        Submodule.span ℤ {z | ∃ g : Γ, ∃ x r, z = Finsupp.single (G.act g x) r - Finsupp.single x r}
        ≤ (P.rel n).comap (liftBase Ω) := by
      refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨x,hx,rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap,single_base]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨x,hx,_,rfl⟩))
      · rintro _ ⟨g,x,r,rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap,map_sub,single_base,single_base]
        exact Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.subset_span ⟨g,x,constant r,by rfl⟩))
    rw [BaseCycle] at hb
    have hc := Submodule.mem_comap.mp (hh hb)
    simp only [Finsupp.sum,map_sum,base_edge] at hc
    change (Finsupp.mapRange constant constant.map_zero b).sum edge ∈ P.rel n
    rw [Finsupp.sum_mapRange_index (by
      intro x; simp [edge] : ∀ x : X _⦋n+1⦌, edge x (0:SimpleFunc Ω ℤ) = 0)]
    exact hc

theorem cost_base [IsProbabilityMeasure μ] (z : ℤ) :
    integralCost μ (constant z) = (z.natAbs : ℝ≥0∞) := by
  change (∫⁻ _ : Ω, (z.natAbs : ℝ≥0∞) ∂μ) = _
  rw [lintegral_const,measure_univ,mul_one]

theorem mass_base [IsProbabilityMeasure μ] (b : Chains ℤ X m) (hb : G.BaseCycle b) :
    P.massInf b (integralCost μ) ≤ ∑ j ∈ b.support, ((b j).natAbs : ℝ≥0∞) := by
  let c := liftBase Ω b
  have he : P.represents c b := by
    change c - c ∈ _
    rw [sub_self]
    exact zero_mem _
  have hs : c.support ⊆ b.support := Finsupp.support_mapRange (hf := constant.map_zero)
  refine le_trans (sInf_le ⟨c,P.base_cycle b hb,he,rfl⟩) ?_
  refine le_trans (sum_congr rfl (fun j _ => cost_base (μ:=μ) (b j))).le ?_
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => bot_le)

end Crossed
end Deck

end
end CapVolume
