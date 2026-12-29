module
public import Proofs.Normal
public import Proofs.Witness

@[expose] public section
open Real Set Filter Topology
namespace SpectralRadii
variable {P : Type} [Group P]

/-- Independently selectable edges, with a reduced representative in
each coordinate and enough new words in the following level. -/
structure Family (C : Columns P) (d : ℝ) where
  v : ℕ → P
  level : ℕ → ℕ
  words : ℕ → Letter → List Letter
  distinct : Function.Injective v
  nontrivial : ∀ i, v i ≠ 1
  asymmetric : ∀ i j, (v i)⁻¹ ≠ v j
  large : ∀ i, 100 * log d ≤ level i
  length : ∀ i j, (words i j).length = level i
  reduced : ∀ i j, Reduced (C.s j) (words i j)
  represents : ∀ i j, disp (C.s j) (words i j) = v i
  isolate : ∀ i, C.Isolated (words i 0)
  next : ∀ i, ∃ q, 8*q ≤ level i + 1 ∧
    ∃ f : (Fin (level i + 1 - 2*q) → Bool) → ℕ, Function.Injective f ∧
      ∀ a, i < f a ∧ level (f a) = level i + 1

namespace Family
variable {C : Columns P} {d : ℝ} (F : Family C d)

def selected (x : Bits) : Set P := {v | ∃ i, x i = true ∧ F.v i = v}

theorem params : Parameters F.selected where
  growing := by
    rintro x y h _ ⟨i,hi,e⟩
    exact ⟨i,le_antisymm (by simp) (hi ▸ h i),e⟩
  localTest := by
    intro x v
    by_cases h : ∃ i, F.v i = v
    · obtain ⟨i,rfl⟩ := h
      have test (u : Bits) : F.v i ∈ F.selected u ↔ u i = true := by
        simp [selected,F.distinct.eq_iff]
      have ht : Tendsto (fun u : Bits => u i) (𝓝 x) (𝓝 (x i)) :=
        (continuous_apply i).continuousAt
      rw [nhds_discrete Bool, tendsto_pure] at ht
      exact ht.mono fun y hy => by rw [test,test,hy]
    · have e (u : Bits) : v ∉ F.selected u := by
        rintro ⟨i,_,hi⟩
        exact h ⟨i,hi⟩
      exact Eventually.of_forall fun y => by simp [e]

theorem insert_child (u : Bits) (i : ℕ) :
    F.selected (firstChild i u) = insert (F.v i) (F.selected (cut i u false)) := by
  ext v
  rw [Set.mem_insert_iff]
  constructor
  · rintro ⟨j,hj,rfl⟩
    by_cases e : j = i
    · exact .inl (by rw [e])
    · right
      refine ⟨j,?_,rfl⟩
      simp [firstChild,cut,Function.update_of_ne e] at hj
      simp [cut,show j < i by omega,hj]
  · rintro (rfl|⟨j,hj,rfl⟩)
    · exact ⟨i,by simp [firstChild,cut],rfl⟩
    · exact F.params.growing (base_le_child u i true false) ⟨j,hj,rfl⟩

theorem fresh (u : Bits) {i j : ℕ} (h : i < j) :
    ¬ edge (F.selected (cut i u false)) 1 (F.v j) ∧
      edge (F.selected (secondChild i u)) 1 (F.v j) := by
  simp only [edge, inv_one,one_mul,mul_one]
  constructor
  · rintro (⟨k,hk,he⟩ | ⟨k,_,he⟩)
    · have e := F.distinct he
      simp [cut,e,not_lt.mpr h.le] at hk
    · exact F.asymmetric j k he.symm
  · exact .inl ⟨j,by simp [secondChild,cut,show ¬ j < i+1 by omega],rfl⟩

theorem splits : Splits (C.words F.selected) d := by
  intro i u
  obtain ⟨q,hq,f,hi,hf⟩ := F.next i
  refine ⟨F.level i,q,F.large i,hq,C.force (normal_form _) (F.insert_child u i)
    (fun j => ⟨F.words i j,F.length i j,F.reduced i j,F.represents i j⟩),?_⟩
  apply C.witnesses (fun z => F.words (f z) 0)
  · intro j k e
    apply hi
    apply F.distinct
    rw [← F.represents (f j) 0,← F.represents (f k) 0]; exact congrArg (disp (C.s 0)) e
  · intro z; rw [F.length,(hf z).2]
  · exact fun z => F.isolate _
  · intro z; rw [F.represents]; exact F.nontrivial _
  · intro z; rw [F.represents]; exact (F.fresh u (hf z).1).1
  · intro z; rw [F.represents]; exact (F.fresh u (hf z).1).2

end Family

/-- Interval lemma for the independent-commutation family. The analytic
input is the minimum formula on the stated window. -/
theorem interval_fill {C : Columns P} {d c : ℝ} {B : ℝ → ℝ} {m : Bits → ℝ}
    (hd : 100000000 ≤ d) (F : Family C d) (hc : 0 < c)
    (hb : ContinuousOn B (Window d))
    (hmin : Minimum (counts (C.words F.selected)) d c B m) :
    range m = Icc (m (fun _ => false)) (m (fun _ => true)) ∧
      m (fun _ => false) < m (fun _ => true) :=
  interval_of_words hd (C.returns F.params) F.splits hc hb hmin

end SpectralRadii
