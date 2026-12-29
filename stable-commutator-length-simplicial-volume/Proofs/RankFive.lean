module
public import Proofs.Approximation

@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Lattice
open Set Filter Topology

/-- A fixed list of test strips. For each e the e-th row uses only v(e). -/
structure Table where
  I : Type
  row : I → ℕ
  z : I → Z
  low : I → ℝ
  high : I → ℝ
  finite : ∀ n, {i | row i ≤ n}.Finite

def Table.truncate (T : Table) (a : V) (v : ℕ → ℝ) (n : ℕ) : Set V :=
  ball ∩ ⋂ i : T.I, ⋂ (_ : T.row i ≤ n),
    {x | |dot (proj a (point (T.z i))) x| ≤ max (T.low i) (min (T.high i) (v (T.row i)))}

def Table.Realizes (T : Table) (a : V) (R : ℕ → ℝ) (N : (ℕ → ℝ) → Seminorm ℝ W) :=
  (∀ t x, N t x = 0 ↔ ∃ c : ℝ, x = c • (-a,(1:ℝ))) ∧
  (∀ e t, R e ≤ t e → t e ≤ 2 * R e → ∃ i, T.row i = e ∧ N t (point (T.z i)) = t e) ∧
  (∀ t t', t ≤ t' → ∀ x, N t x ≤ N t' x) ∧
  ∀ (v : ℕ → ℕ → ℝ) (t : ℕ → ℝ), Antitone v →
    (∀ e, Tendsto (fun n => v n e) atTop (𝓝 (t e))) → ∀ x,
      let f := fun n => height (T.truncate a (v n) n) (proj a x)
      Antitone f ∧ Tendsto f atTop (𝓝 (N t x))

theorem prescribed (a : V) (dense : DenseRange (fun z => proj a (point z)))
    (R : ℕ → ℝ) (hR : ∀ i, 0 < R i) :
    ∃ (T : Table) (N : (ℕ → ℝ) → Seminorm ℝ W), T.Realizes a R N := by
  obtain ⟨M⟩ := mesh_exists
  obtain ⟨D⟩ := M.frame_exists hR dense
  let T : Table := ⟨M.Idx,Sigma.fst,D.z,M.left R,M.right R,
    fun n => Mesh.Frame.finite_stage (M := M) n⟩
  refine ⟨T,D.N hR,D.kernel hR,?_,fun _ _ h x => D.mono hR h x,
    fun _ _ h ht x => D.approximations hR h ht x⟩
  intro e t h h'
  obtain ⟨b,hb⟩ := M.captures e h h'
  exact ⟨⟨e,b⟩,rfl,(D.at_point hR t ⟨e,b⟩).trans hb⟩

theorem rank_five :
    ∃ a : V, ∀ R : ℕ → ℝ, (∀ e, 0 < R e) →
      ∃ (T : Table) (N : (ℕ → ℝ) → Seminorm ℝ W), T.Realizes a R N := by
  obtain ⟨a,ha⟩ := dense_projection
  exact ⟨a,prescribed a ha⟩

end DiagonalAmalgam.Lattice
