module
public import Proofs.Realization
@[expose] public section
open Real Set Filter Topology
namespace SpectralRadii
variable {P : Type} [Group P]

namespace Columns
variable (C : Columns P)

noncomputable def series (D : Set P) (t : ℝ) :=
  ∑' l, ((C.words (fun _ => D) (fun _ => false) l).card : ℝ) * t^l

def toggleEdges (E D : Set P) (x : Bits) : Set P := if x 0 then D else E

omit [Group P] in
theorem two_points {E D : Set P} (h : E ⊆ D) : Parameters (toggleEdges E D) where
  growing := by
    intro x y he
    have := he 0
    unfold toggleEdges
    cases hx : x 0 <;> cases hy : y 0 <;> simp [hx,hy] at this ⊢
    exact h
    exact (by decide : ¬ true ≤ false) this |>.elim
  localTest := by
    intro x v
    have ht : Tendsto (fun u : Bits => u 0) (𝓝 x) (𝓝 (x 0)) :=
      (continuous_apply 0).continuousAt
    rw [nhds_discrete Bool,tendsto_pure] at ht
    exact ht.mono fun y hy => by simp [toggleEdges,hy]

theorem series_eq (E : Bits → Set P) (x : Bits) (t : ℝ) :
    C.series (E x) t = green (counts (C.words E)) x t := by
  classical
  rfl

theorem compare_one {E : Set P} {v : P} {n : ℕ}
    (hv : ∀ j, ∃ a : List Letter, a.length = n ∧ Reduced (C.s j) a ∧ disp (C.s j) a = v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/1000)) :
    0 ≤ C.series (insert v E) t - C.series E t ∧
    C.series (insert v E) t - C.series E t ≤ 20000 * t^(4*n+4) * (11/10:ℝ)^(4*n) := by
  let F := toggleEdges E (insert v E)
  let x : Bits := fun _ => false
  let y : Bits := fun _ => true
  have H := C.returns (two_points (subset_insert v E))
  have xy : x ≤ y := fun i => by simp [x,y]
  have force : Forced (C.words F) x y (4*n+4) := C.force (normal_form _) rfl hv
  change 0 ≤ C.series (F y) t - C.series (F x) t ∧
    C.series (F y) t - C.series (F x) t ≤ _
  rw [series_eq,series_eq]
  constructor
  · exact sub_nonneg.mpr ((H.walks.summable x ht).tsum_le_tsum
      (fun i => mul_le_mul_of_nonneg_right (H.walks.mono x y xy i) (pow_nonneg ht.1 _))
      (H.walks.summable y ht))
  · refine le_trans (sum_forced H.walks ht xy ?_) (normalize_forced ht n)
    intro l
    obtain ⟨p,hp⟩ := force l
    rw [H.increments xy]
    exact_mod_cast count_forced _ p hp

theorem compare_many {E D : Set P} {n : ℕ} (h : E ⊆ D) (V : Finset P)
    (fresh : ∀ v ∈ V, v ≠ 1 ∧ ¬ edge E 1 v ∧ edge D 1 v)
    (repr : ∀ v ∈ V, ∃ a : List Letter, a.length = n ∧ C.Isolated a ∧ disp (C.s 0) a = v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/1000)) :
    V.card * t^(4*n+4) ≤ C.series D t - C.series E t := by
  classical
  let F := toggleEdges E D
  let x : Bits := fun _ => false
  let y : Bits := fun _ => true
  have H := C.returns (two_points h)
  have xy : x ≤ y := fun i => by simp [x,y]
  change _ ≤ C.series (F y) t - C.series (F x) t
  rw [series_eq,series_eq]
  apply sum_witnesses H.walks ht xy
  rw [H.increments xy]
  choose a ha hi he using fun v : ↥V => repr _ v.property
  have get (v : ↥V) : ∃ w : Fin (4*n+4) → Letter, List.ofFn w = testWord (C.u 0) (a v) := by
    have length : (testWord (C.u 0) (a v)).length = 4*n+4 :=
      alternating_length _ (ha v) (by simp [ha])
    exact ⟨_,(List.ofFn_congr length (testWord (C.u 0) (a v)).get).symm.trans (List.ofFn_get _)⟩
  choose f hf using get
  have inj : Function.Injective f := by
    intro i j e
    have eq := testWord_inj ((ha i).trans (ha j).symm) (u := C.u 0)
      (by rw [← hf,← hf,e])
    exact Subtype.ext (by rw [← he i,← he j,eq])
  have sub : ∀ v, f v ∈ C.words F y (4*n+4) \ C.words F x (4*n+4) := by
    intro v
    obtain ⟨hn,hold,hnew⟩ := fresh _ v.property
    have hn' := (he v).trans_ne hn
    rw [Finset.mem_sdiff,mem_words,mem_words,hf,C.test_closes (hi v) hn',
      C.test_closes (hi v) hn',he]
    exact ⟨hnew,hold⟩
  have hc := Finset.card_le_card_of_injOn f (s := Finset.univ)
    (t := C.words F y (4*n+4) \ C.words F x (4*n+4)) (fun v _ => sub v) inj.injOn
  simp at hc
  exact_mod_cast hc

end Columns
end SpectralRadii
