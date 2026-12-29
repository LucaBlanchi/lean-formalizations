module
public import Proofs.Covariant
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical InnerProductSpace Module
open scoped Pointwise ENNReal RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "μ" => (Measure.haar : Measure G)

abbrev Hil (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :=
  Lp ℝ 2 (Measure.haar : Measure G)

local instance : SemigroupAction (DomMulAct G) (Hil G) := (inferInstance : MulAction (DomMulAct G) (Hil G)).toSemigroupAction

def move (g : G) : Hil G ≃ₗᵢ[ℝ] Hil G where
  toFun x := DomMulAct.mk g⁻¹ • x
  invFun x := DomMulAct.mk g • x
  left_inv x := by
    refine (mul_smul (DomMulAct.mk g) (DomMulAct.mk g⁻¹) x).symm.trans ?_
    rw [← DomMulAct.mk_mul,inv_mul_cancel]; simp
  right_inv x := by
    refine (mul_smul (DomMulAct.mk g⁻¹) (DomMulAct.mk g) x).symm.trans ?_
    rw [← DomMulAct.mk_mul,mul_inv_cancel]; simp
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  norm_map' _ := DomMulAct.norm_smul_Lp _ _

def regular : Action G (Hil G) where
  act := move
  one x := by change DomMulAct.mk (1:G)⁻¹ • x = _; simp
  mul g h x := by
    change DomMulAct.mk (g*h)⁻¹ • x = DomMulAct.mk g⁻¹ • DomMulAct.mk h⁻¹ • x
    rw [mul_inv_rev,DomMulAct.mk_mul]
    exact mul_smul (DomMulAct.mk g⁻¹) (DomMulAct.mk h⁻¹) x
  cont := by
    have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
    exact (DomMulAct.continuous_mk.comp (continuous_fst.inv)).smul continuous_snd

theorem moved {h : G} (ne : h ≠ 1) : ∃ v : Hil G, regular.act h v ≠ v := by
  obtain ⟨f,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (X:=G) (x:=1)) (isClosed_singleton (x:=h⁻¹))
    (by simp [ne])
  let g : C(G,ℝ) := ⟨fun x => f (h⁻¹*x), by fun_prop⟩
  let L : C(G,ℝ) →L[ℝ] Hil G := ContinuousMap.toLp 2 μ ℝ
  have e : regular.act h (L f) = L g := by
    apply Lp.ext
    have q : (L f) =ᵐ[μ] (⇑f : G → ℝ) :=
      ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ f
    have p := (measurePreserving_mul_left μ h⁻¹).quasiMeasurePreserving.ae_eq_comp q
    exact (DomMulAct.smul_Lp_ae_eq (DomMulAct.mk h⁻¹) (L f)).trans
      (p.trans (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ g).symm)
  refine ⟨L f,?_⟩
  rw [e]
  intro eq
  have k : g = f := ContinuousMap.toLp_injective μ eq
  have r : f (h⁻¹*1) = f 1 := congrArg (fun z : C(G,ℝ) => z 1) k
  rw [mul_one,show f h⁻¹ = 1 from h1 rfl,show f 1 = 0 from h0 rfl] at r
  exact one_ne_zero r
end Gleason
