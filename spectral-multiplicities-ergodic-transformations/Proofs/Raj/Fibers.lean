module
public import Proofs.Raj.Charts

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {K : Set Torus} {L : AddSubgroup Torus} {q r n m : ℕ}

lemma permutes (hi : IndependentMod L (fun x : K => x.val))
    (hq : 0 < q) (hr : 0 < r) {x : Y n} {y : Y m}
    (hx : x ∈ chart K n) (hy : y ∈ chart K m) (he : freq q x - freq r y ∈ L) :
    ∃ σ : Fin n ≃ Fin m, ∀ i, x i = y (σ i) ∧ q = r := by
  let X (i : Fin n) : K := ⟨_,hx.1 i⟩
  let Y' (i : Fin m) : K := ⟨_,hy.1 i⟩
  let w (_ : K) := 1
  let e (i : Fin n) := (x i).2
  let f (i : Fin m) := (y i).2
  have hX : Injective X := fun _ _ h => hx.2 (congrArg Subtype.val h)
  have hY : Injective Y' := fun _ _ h => hy.2 (congrArg Subtype.val h)
  have hc : coefficients q w X e = coefficients r w Y' f := by
    apply sub_eq_zero.mp
    apply hi
    rw [map_sub,evaluate_coeff,evaluate_coeff]
    simpa only [frequency,freq,angle,X,Y',e,f,w,one_smul] using he
  have hw (x : K) : 0 < w x := Nat.one_pos
  choose a ha using matched hq hw hX hY hc
  choose b hb using matched hr hw hY hX hc.symm
  have h₁ : LeftInverse b a := fun i => hX ((hb (a i)).1.symm.trans (ha i).1.symm)
  have h₂ : RightInverse b a := fun j => hY ((ha (b j)).1.symm.trans (hb j).1.symm)
  exact ⟨⟨a,b,h₁,h₂⟩,fun i =>
    ⟨Prod.ext (congrArg Subtype.val (ha i).1) (ha i).2.1,(ha i).2.2⟩⟩

lemma sc_chart (hc : IsClosed K) {C : Set (Y n)} (hC : IsClosed C) :
    IsSigmaCompact (chart K n ∩ C) := by
  let A (m : ℕ) := {z : Y n | (∀ i, (z i).1 ∈ K) ∧
    ∀ i j, i ≠ j → err m ≤ dist (z i).1 (z j).1}
  have eq : chart K n ∩ C = ⋃ m, (A m ∩ C) := by
    ext z
    constructor
    · rintro ⟨⟨h,h'⟩,h''⟩
      have he : ∀ᶠ m in atTop, ∀ i j, i ≠ j → err m ≤ dist (z i).1 (z j).1 := by
        apply eventually_all.mpr
        intro i
        apply eventually_all.mpr
        intro j
        by_cases hij : i = j
        · simp [hij]
        have et : Tendsto err atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [et.eventually (gt_mem_nhds (dist_pos.mpr (h'.ne hij)))] with m hm using
          fun _ => hm.le
      obtain ⟨m,hm⟩ := he.exists
      exact Set.mem_iUnion.mpr ⟨m,⟨h,hm⟩,h''⟩
    · intro hz
      obtain ⟨m,⟨h,hm⟩,h'⟩ := Set.mem_iUnion.mp hz
      exact ⟨⟨h,fun i j he => by
        by_contra hn
        exact dist_pos.mp ((epos m).trans_le (hm i j hn)) he⟩,h'⟩
  rw [eq]
  refine isSigmaCompact_iUnion_of_isCompact _ fun m => IsClosed.isCompact (IsClosed.inter ?_ hC)
  simp only [A,Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_iInter fun i => hc.preimage (continuous_fst.comp (continuous_apply i))).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop))

end SpectralMultiplicity.Raj
