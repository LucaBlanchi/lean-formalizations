module
public import Proofs.Grid

@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Lattice
namespace Mesh
variable (M : Mesh)

structure Frame (R : ℕ → ℝ) (a : V) where
  z : M.Idx → Z
  near : M.Near (fun i => direction (proj a (point (z i))))
  longer : ∀ i, M.right R i < len (proj a (point (z i)))
  shorter : ∀ i, len (proj a (point (z i))) < M.right R i + M.width' R i.1

theorem frame_exists {R : ℕ → ℝ} (hR : ∀ i, 0 < R i) {a : V}
    (dense : DenseRange (fun z => proj a (point z))) :
    Nonempty (M.Frame R a) := by
  have h (i : M.Idx) : 0 < M.right R i := by
    have := M.ends hR R i
    linarith [hR i.1]
  choose z hz using fun i => sector dense (M.middle i) (M.middle_small i) (h i)
    (lt_add_of_pos_right _ (M.width_pos hR _)) (div_pos (M.pos _) (by norm_num : (0:ℝ)<4))
  exact ⟨z,fun i => (hz i).2.2,fun i => (hz i).1,fun i => (hz i).2.1⟩

namespace Frame
variable {M} {R : ℕ → ℝ} {a : V} (D : M.Frame R a)
variable (hR : ∀ i, 0 < R i)

def w (i) := proj a (point (D.z i))

include hR in
theorem pos (i) : 0 < len (D.w i) := by
  have := M.ends hR R i
  unfold w
  linarith [D.longer i,hR i.1]

def cuts (hR : ∀ i, 0 < R i) (v : ℕ → ℝ) : Cuts M.Idx where
  u i := direction (D.w i)
  r i := M.clip R v i / len (D.w i)
  unit i := dir_unit _ (D.pos hR i)
  lo i := (M.relative hR v i (D.longer i) (D.shorter i)).2.1
  hi i := (M.relative hR v i (D.longer i) (D.shorter i)).2.2
  apart i _j h := (small_dot D.near (fun k => dir_unit _ (D.pos hR k)) h).trans
    (M.relative hR v i (D.longer i) (D.shorter i)).1

def N (hR : ∀ i, 0 < R i) (v : ℕ → ℝ) := (D.cuts hR v).norm.comp (proj a)

theorem at_point (v : ℕ → ℝ) (i : M.Idx) :
    D.N hR v (point (D.z i)) = M.clip R v i := by
  let C := D.cuts hR v
  have he : D.w i = len (D.w i) • C.u i := (dir_eq _ (D.pos hR i)).symm
  change C.norm (D.w i) = _
  rw [he,map_smul_eq_mul,C.norm_value,Real.norm_eq_abs,abs_of_pos (D.pos hR i)]
  exact mul_div_cancel₀ _ (D.pos hR i).ne'

theorem kernel (v : ℕ → ℝ) (x : W) :
    D.N hR v x = 0 ↔ ∃ t : ℝ, x = t • (-a,(1 : ℝ)) := by
  rw [← proj_zero]
  change (D.cuts hR v).norm (proj a x) = 0 ↔ _
  exact ⟨fun h => Classical.byContradiction fun hn => ((D.cuts hR v).norm_pos hn).ne' h,
    fun h => by rw [h,map_zero]⟩

theorem mono {v v' : ℕ → ℝ} (h : v ≤ v') (x : W) : D.N hR v x ≤ D.N hR v' x := by
  let C := D.cuts hR v
  let C' := D.cuts hR v'
  refine upper _ C.nonempty _ _ ?_
  intro z hz
  apply lower (K := body C'.u C'.r) (fun _ hw => hw.1)
  refine ⟨hz.1,fun i => (hz.2 i).trans ?_⟩
  apply div_le_div_of_nonneg_right _ (D.pos hR i).le
  exact max_le_max le_rfl (min_le_min le_rfl (h _))

end Frame
end Mesh

/-- A single projection and a fixed countable set of candidate points work
for every sequence. Even the dependence of the seminorm on the data is monotone. -/
theorem interpolate :
    ∃ a : V, ∀ R : ℕ → ℝ, (∀ e, 0 < R e) →
      ∃ N : (ℕ → ℝ) → Seminorm ℝ W, (∀ v v', v ≤ v' → ∀ x, N v x ≤ N v' x) ∧
        (∀ v x, N v x = 0 ↔ ∃ t : ℝ, x = t • (-a,(1:ℝ))) ∧
        ∀ e, ∃ S : Finset Z, ∀ v, R e ≤ v e → v e ≤ 2*R e → ∃ z ∈ S, N v (point z) = v e := by
  classical
  obtain ⟨a,ha⟩ := dense_projection
  obtain ⟨M⟩ := mesh_exists
  refine ⟨a,fun R hR => ?_⟩
  obtain ⟨D⟩ := M.frame_exists hR ha
  refine ⟨D.N hR,fun _ _ h x => D.mono hR h x,D.kernel hR,fun e => ?_⟩
  refine ⟨Finset.univ.image (fun b : M.Box e => D.z ⟨e,b⟩),fun v h h' => ?_⟩
  obtain ⟨b,hb⟩ := M.captures e h h'
  exact ⟨_,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,(D.at_point hR v ⟨e,b⟩).trans hb⟩

end DiagonalAmalgam.Lattice
