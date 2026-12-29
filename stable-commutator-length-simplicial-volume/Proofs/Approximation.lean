module
public import Proofs.Nested

@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Lattice.Mesh.Frame
open Set Filter Topology
variable {M : Mesh} {R : ℕ → ℝ} {a : V} (D : M.Frame R a) (hR : ∀ i, 0 < R i)

def stage (v : ℕ → ℕ → ℝ) (n : ℕ) : Set V :=
  ball ∩ ⋂ i : M.Idx, ⋂ (_ : i.1 ≤ n), {z | |dot (D.w i) z| ≤ M.clip R (v n) i}

theorem finite_stage (n : ℕ) :
    {i : M.Idx | i.1 ≤ n}.Finite := by
  let f : (Σ e : Fin (n+1), M.Box e.val) → M.Idx := fun x => ⟨x.1.val,x.2⟩
  apply (Set.finite_range f).subset
  rintro ⟨e,b⟩ (he : e ≤ n)
  exact ⟨⟨⟨e,by omega⟩,b⟩,rfl⟩

theorem closed_stage (v : ℕ → ℕ → ℝ) (n) : IsClosed (D.stage v n) :=
  compact_ball.isClosed.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by unfold dot; fun_prop) continuous_const)

theorem mem_stage {v : ℕ → ℕ → ℝ} {n} {z : V} :
    z ∈ D.stage v n ↔ dot z z ≤ 1 ∧ ∀ i : M.Idx, i.1 ≤ n →
      |dot (D.w i) z| ≤ M.clip R (v n) i := by
  simp [stage,ball]

theorem anti_stage {v : ℕ → ℕ → ℝ} (h : Antitone v) : Antitone (D.stage v) := by
  intro m n hmn z hz
  obtain ⟨h₁,h₂⟩ := (D.mem_stage).mp hz
  exact D.mem_stage.mpr ⟨h₁,fun i hi => (h₂ i (hi.trans hmn)).trans
    (max_le_max le_rfl (min_le_min le_rfl (h hmn _)))⟩

theorem body_eq (t : ℕ → ℝ) (z : V) :
    z ∈ body (D.cuts hR t).u (D.cuts hR t).r ↔
      dot z z ≤ 1 ∧ ∀ i, |dot (D.w i) z| ≤ M.clip R t i := by
  have he (i) : |dot (D.cuts hR t |>.u i) z| ≤ (D.cuts hR t).r i ↔
      |dot (D.w i) z| ≤ M.clip R t i := by
    change |dot (direction (D.w i)) z| ≤ M.clip R t i / len (D.w i) ↔ _
    rw [le_div_iff₀ (D.pos hR i),mul_comm,← abs_of_pos (D.pos hR i),← abs_mul,← dot_smul,
      dir_eq _ (D.pos hR i)]
  exact and_congr_right (fun _ => forall_congr' he)

theorem limit_stage {v : ℕ → ℕ → ℝ} (h : Antitone v) {t : ℕ → ℝ}
    (ht : ∀ e, Tendsto (fun n => v n e) atTop (𝓝 (t e))) :
    (⋂ n, D.stage v n) = body (D.cuts hR t).u (D.cuts hR t).r := by
  ext z
  rw [body_eq,mem_iInter]
  simp only [mem_stage]
  constructor
  · intro hz
    refine ⟨(hz 0).1,fun i => ?_⟩
    have hc : Tendsto (fun n => M.clip R (v n) i) atTop (𝓝 (M.clip R t i)) :=
      tendsto_const_nhds.max (tendsto_const_nhds.min (ht i.1))
    exact ge_of_tendsto hc (eventually_atTop.2 ⟨i.1,fun n hn => (hz n).2 i hn⟩)
  · rintro ⟨hz,he⟩ n
    refine ⟨hz,fun i _ => (he i).trans ?_⟩
    exact max_le_max le_rfl (min_le_min le_rfl (le_of_tendsto (ht i.1)
      (eventually_atTop.2 ⟨n,fun m hm => h hm _⟩)))

theorem approximations {v : ℕ → ℕ → ℝ} (h : Antitone v) {t : ℕ → ℝ}
    (ht : ∀ e, Tendsto (fun n => v n e) atTop (𝓝 (t e))) (x : W) :
    Antitone (fun n => height (D.stage v n) (proj a x)) ∧
    Tendsto (fun n => height (D.stage v n) (proj a x)) atTop (𝓝 (D.N hR t x)) := by
  have e := D.limit_stage hR h ht
  have hne : (⋂ n, D.stage v n).Nonempty := by rw [e]; exact (D.cuts hR t).nonempty
  have he := nested (D.anti_stage h) (D.closed_stage v) (fun _ => inter_subset_left) hne (proj a x)
  rw [e] at he
  exact he

end DiagonalAmalgam.Lattice.Mesh.Frame
