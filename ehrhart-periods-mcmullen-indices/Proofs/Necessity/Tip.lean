module
public import Proofs.Necessity.Fold

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}
variable {D h d r k : ℕ}

omit [Fintype ι] in
theorem tip_grid (hm : Grid ((h:ℝ) • V m)) (he : ∀ i ≠ m, Grid ((D:ℝ) • V i)) :
    Grid (bary V (tip m s h D)) := by
  apply grid_sum
  intro i _
  by_cases e : i = m
  · subst i; simpa [tip] using hm
  by_cases hi : i ∈ s
  · simpa [tip,e,hi] using he i e
  simp [tip,e,hi,Grid.zero]

theorem tip_sum : SumClass D h (tip m s h D) := by
  have eq (i) : tip m s h D i =
      (if i = m then (h:ℝ) else 0) + if i ∈ s.erase m then (D:ℝ) else 0 := by
    by_cases e : i = m <;> simp [tip,e]
  refine ⟨(s.erase m).card,?_⟩
  simp [eq,sum_add_distrib,add_comm,-mem_erase]

omit [Fintype J] in
theorem tip_rest (hd : 0 < D) : ∀ i ∈ s, i ≠ m →
    0 < tip m s h D i ∧ tip m s h D i ≤ D := by
  intro i hi ne
  simp [tip,hi,ne,hd]

omit [Fintype J] in
theorem tip_off (hm : m ∈ s) : ∀ i ∉ s, tip m s h D i = 0 := by
  intro i hi
  simp [tip,hi,show i ≠ m from fun e => hi (e.symm ▸ hm)]

abbrev Pac (V : J → ι → ℝ) (m : J) (s : Finset J) (h D r : ℕ) :=
  packet V m s (ht m h D) D r

omit [Fintype ι] in
theorem target (hm : m ∈ s) (hh : 0 < h) (hd : 0 < D) (he : ∀ i ≠ m, Grid ((D:ℝ) • V i)) :
    tip m s 0 D ∈ Pac V m s h D 0 := by
  apply (packet_iff hm).mpr
  exact ⟨⟨by simp [tip,hh],tip_rest hd,tip_off hm⟩,tip_grid (by simp [Grid.zero]) he,tip_sum⟩

omit [Fintype ι] in
theorem fold_packet {u : J → ℝ} (hm : m ∈ s) (hh : 0 < h) (hd : 0 < D)
    (gm : Grid ((h:ℝ) • V m)) (he : ∀ i ≠ m, Grid ((D:ℝ) • V i))
    (hu : u m = 0) (seed : w m = 0 → u ∈ Pac V m s h D h) (hw : w ∈ Pac V m s h D h) :
    fold m s h D u w ∈ Pac V m s h D 0 := by
  obtain ⟨b,g,c⟩ := (packet_iff hm).mp hw
  apply (packet_iff hm).mpr
  unfold fold base
  by_cases e : w m = 0
  · rw [ite_eq_left e]
    obtain ⟨a,y,z⟩ := (packet_iff hm).mp (seed e)
    exact ⟨warp_box b (by simp [hu,e,hh]) a.2.1 a.2.2,warp_grid g y he,warp_sum c z⟩
  rw [ite_eq_right e]
  have lt := lt_of_le_of_ne b.1.1 (Ne.symm e)
  have bd := b.1.2
  exact ⟨warp_box b (by simp [tip]; constructor <;> linarith) (tip_rest hd) (tip_off hm),
    warp_grid g (tip_grid gm he) he,warp_sum c tip_sum⟩

end EhrhartCaps.Nec
