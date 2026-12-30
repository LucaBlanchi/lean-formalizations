module
public import Proofs.Raj.Limit

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

lemma full_indep (L : AddSubgroup Torus) (K : Set Torus)
    (h : ∀ u : Test L, Pass u K) : IndependentMod L (fun x : K => x.val) := by
  intro c hc
  by_contra ne
  let k := c.support.card
  let u := c.support.equivFin.symm
  let y (i : Fin k) : K := (u i).val
  let a (i : Fin k) := c (y i)
  let x (i : Fin k) := (y i).val
  have ha (i : Fin k) : a i ≠ 0 := Finsupp.mem_support_iff.mp (u i).property
  have hx : Injective x := fun i j he => u.injective (Subtype.ext (Subtype.ext he))
  have eq : combo a x = evaluate (fun z : K => z.val) c := by
    unfold evaluate combo
    rw [Finsupp.liftAddHom_apply,Finsupp.sum]
    simp only [zmultiplesHom_apply]
    exact (u.sum_comp (fun z : c.support => c z.val • z.val.val)).trans
      (sum_attach c.support fun z => c z • z.val)
  have he : ∀ᶠ m in atTop, ∀ i j, i ≠ j → err m ≤ dist (x i) (x j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · simp [hij]
    have et : Tendsto err atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [et.eventually (gt_mem_nhds (dist_pos.mpr (hx.ne hij)))] with m hm using
      fun _ => hm.le
  obtain ⟨m,hm⟩ := he.exists
  let i : Fin k := ⟨0, Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr ne)⟩
  let A : Test L := ⟨k,⟨(a,i),ha i⟩,⟨_,hc⟩,m⟩
  exact h A x (fun i => (y i).property) hm eq

theorem independent (L : AddSubgroup Torus) [Countable L] :
    ∃ (K : Set Torus) (μ : Measure Torus), IsCompact K ∧ IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ K) ∧ IndependentMod L (fun x : K => x.val) ∧ Fades μ := by
  have : Nonempty (Test L) := ⟨⟨1,⟨(fun _ => 1,0),by simp⟩,0,0⟩⟩
  obtain ⟨u,hu⟩ := exists_surjective_nat (Test L)
  obtain ⟨S,h,hp,hf⟩ := nest u
  obtain ⟨μ,hm,hk,ht⟩ := limit S h hf
  refine ⟨_,μ,(isClosed_iInter (fun i => (S i).closed)).isCompact,hm,hk,full_indep L _ ?_,ht⟩
  intro a
  obtain ⟨i,rfl⟩ := hu a
  exact fun x hx => hp i x (fun l => Set.mem_iInter.mp (hx l) (i+1))

end SpectralMultiplicity.Raj
