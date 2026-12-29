module
public import Proofs.Trap
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U Q : Set G} {w : G → ℝ} {a : ℝ}


def powerExit (U : Set G) (x : G) := sInf {i : ℕ | x^i ∉ U}
def norm (U : Set G) (x : G) := 1 / (powerExit U x : ℝ)
def Isolated (U : Set G) := ∀ g : G, g ≠ 1 → ∃ j : ℕ, g^j ∉ (closure U)^3

section
omit [LocallyCompactSpace G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
theorem before {x : G} {n : ℕ} (h : n < powerExit U x) : x^n ∈ U := by
  by_contra e
  exact h.not_ge (Nat.sInf_le (s:={i : ℕ | x^i ∉ U}) e)

theorem at_exit {x : G} (h : ∃ n : ℕ, x^n ∉ U) : x^(powerExit U x) ∉ U :=
  Nat.sInf_mem (s:={i : ℕ | x^i ∉ U}) h

theorem norm_one (h : (1:G) ∈ U) : norm U 1 = 0 := by simp [norm,powerExit,h]

theorem norm_sym (h : U⁻¹ = U) (x : G) : norm U x⁻¹ = norm U x := by
  have e (i : ℕ) : (x⁻¹)^i ∈ U ↔ x^i ∈ U := by
    rw [inv_pow]
    change x^i ∈ U⁻¹ ↔ _
    rw [h]
  simp only [norm,powerExit,e]

theorem norm_pos (h : 1 ∈ U) {x : G} (e : ∃ i : ℕ, x^i ∉ U) : 0 < norm U x := by
  have k : powerExit U x ≠ 0 := fun z => at_exit e (by rw [z,pow_zero]; exact h)
  unfold norm; positivity

theorem threshold {l : List G} (e : ∀ q ∈ l, q ≠ 1 → 0 < w q) :
    ∃ t : ℝ, 0 < t ∧ ∀ q ∈ l, q ≠ 1 → t ≤ w q := by
  induction l with
  | nil => exact ⟨1,by simp⟩
  | cons q l ih =>
    obtain ⟨t,ht,u⟩ := ih (fun y hy => e y (by simp [hy]))
    by_cases h : q = 1
    · exact ⟨t,ht,by simpa [h] using u⟩
    refine ⟨min t (w q),lt_min ht (e q (by simp) h),?_⟩
    intro x hx ne
    rcases List.mem_cons.mp hx with rfl|p
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (u _ p ne)
end

omit [LocallyCompactSpace G] [IsTopologicalGroup G] [T2Space G] in
theorem in_triple (h : 1 ∈ U) : U ⊆ (closure U)^3 := by
  exact subset_closure.trans (by
    simpa using Set.pow_subset_pow_right (subset_closure h) (by decide : 1 ≤ 3))

omit [LocallyCompactSpace G] in
theorem uniform (u : Window U) (h : Isolated U) {V : Set G} (v : V ∈ 𝓝 (1:G)) :
    ∃ J : ℕ, 0 < J ∧ ∀ g ∉ V, ∃ i : ℕ, i ≤ J ∧ g^i ∉ (closure U)^3 := by
  have cl : IsCompact ((closure U)^3) := by
    rw [pow_succ,sq]; exact (u.compact.mul u.compact).mul u.compact
  let f (i : ℕ) := (fun x : G => x^i) ⁻¹' ((closure U)^3)ᶜ
  have cover : (closure U)^3 \ interior V ⊆ ⋃ i, f i := by
    rintro g ⟨_,hg⟩
    exact mem_iUnion.mpr (h g (by rintro rfl; exact hg (mem_interior_iff_mem_nhds.mpr v)))
  obtain ⟨s,e⟩ := (cl.diff isOpen_interior).elim_finite_subcover f
    (fun i => cl.isClosed.isOpen_compl.preimage (continuous_id.pow i)) cover
  refine ⟨s.sup id + 1,by omega,fun g hg => ?_⟩
  by_cases k : g ∈ (closure U)^3
  · obtain ⟨i,hi,z⟩ := mem_iUnion₂.mp (e ⟨k,fun y => hg (interior_subset y)⟩)
    exact ⟨i,le_trans (Finset.le_sup (f:=id) hi) (Nat.le_succ _),z⟩
  exact ⟨1,by omega,by simpa using k⟩

end Gleason
