module
public import Proofs.Family

@[expose] public section
open Real Set
namespace SpectralRadii

/-- Attainment of the minimum in the variational problem, without assuming
a priori that such a function of the bit sequence exists. -/
theorem exists_minimum {a : Bits → ℕ → ℝ} {d : ℝ} (hd : 100000000 ≤ d)
    (H : Walks a) (c : ℝ) {B : ℝ → ℝ} (hb : ContinuousOn B (Window d)) :
    ∃ m, Minimum a d c B m := by
  have hd0 : 0 < d := by linarith
  have hs : 10000 ≤ √d := by rw [Real.le_sqrt (by norm_num) hd0.le]; linarith
  have hu : 10 / √d ≤ 1/1000 := by rw [div_le_iff₀ (by linarith : 0 < √d)]; linarith
  have hl : 0 < 1 / (8 * √d) := by positivity
  have ht (t : Domain d) : 0 < t.val := hl.trans_le t.property.1
  let obj := fun p : Window d × Domain d => B p.1 + c / (p.2:ℝ)
  have hc : Continuous obj := by
    rw [continuousOn_iff_continuous_domRestrict] at hb
    exact (hb.comp continuous_fst).add (continuous_const.div
      (continuous_subtype_val.comp continuous_snd) (fun p => (ht p.2).ne'))
  let S := fun x => {p : Window d × Domain d | p.2.val * green a x p.2 = p.1.val}
  have compact (x) : IsCompact (S x) := by
    apply IsClosed.isCompact
    exact isClosed_eq ((continuous_subtype_val.comp continuous_snd).mul
      ((H.joint hl.le hu).comp (continuous_const.prodMk continuous_snd)))
      (continuous_subtype_val.comp continuous_fst)
  have ne (x) : (S x).Nonempty := by
    have le : 1 / (4 * √d) ≤ 10/√d := by
      have hp : 0 < √d := by linarith
      field_simp
      norm_num
    have hw : 1 / (4 * √d) ∈ Icc (2*(1/(8*√d))) (10/√d) := ⟨le_of_eq (by ring),le⟩
    obtain ⟨t,he⟩ := H.solve x hl.le hu hw
    exact ⟨(⟨_,le_rfl,le⟩,t),he⟩
  choose r hr hm using fun x => (compact x).exists_isMinOn (ne x) hc.continuousOn
  refine ⟨fun x => obj (r x),fun x => ⟨⟨_,(r x).1.property,_,(r x).2.property,hr x,rfl⟩,?_⟩⟩
  rintro y ⟨w,hw,t,ht',he,rfl⟩
  exact hm x (a := (⟨w,hw⟩,⟨t,ht'⟩)) he

/-- The set of values of the variational formula is a nontrivial compact
interval. The identification with operator norms is a separate step. -/
theorem variation {P : Type} [Group P] {C : Columns P} {d c : ℝ} {B : ℝ → ℝ}
    (hd : 100000000 ≤ d) (F : Family C d) (hc : 0 < c)
    (hb : ContinuousOn B (Window d)) :
    ∃ m, Minimum (counts (C.words F.selected)) d c B m ∧
      range m = Icc (m (fun _ => false)) (m (fun _ => true)) ∧
      m (fun _ => false) < m (fun _ => true) := by
  obtain ⟨m,hm⟩ := exists_minimum hd (C.returns F.params).walks c hb
  exact ⟨m,hm,interval_fill hd F hc hb hm⟩

end SpectralRadii
