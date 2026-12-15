module

public import Matrices.DiscreteTranslate
public import Matrices.IntegerNeighborhood
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section


namespace Matrices
open Matrix

def integralGLMap (n : ℕ) : GL (Fin n) ℤ →* GL (Fin n) ℝ :=
  GeneralLinearGroup.map (Int.castRingHom ℝ)

def integralGL (n : ℕ) : Subgroup (GL (Fin n) ℝ) := (integralGLMap n).range

theorem integralGLMap_injective (n : ℕ) : Function.Injective (integralGLMap n) := by
  intro g h e
  apply Units.ext
  ext i j
  exact Int.cast_injective (α := ℝ) (congrArg (fun A : GL (Fin n) ℝ => A i j) e)

instance integralGL_discrete (n : ℕ) : DiscreteTopology (integralGL n) := by
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  let W (i j : Fin n) : Set (integralGL n) :=
    {g | |g.val i j - ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ)| < 1}
  have hw (i j : Fin n) : IsOpen (W i j) := by
    have hc : Continuous (fun g : integralGL n => g.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    exact isOpen_lt (((hc.matrix_elem i j).sub continuous_const).abs) continuous_const
  have he : ({1} : Set (integralGL n)) = ⋂ i, ⋂ j, W i j := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_iInter, W, Set.mem_ofPred_eq]
    constructor
    · rintro rfl i j
      change |(1 : Matrix (Fin n) (Fin n) ℝ) i j - _| < 1
      simp [Matrix.one_apply]
    · intro hg
      obtain ⟨A, hA⟩ := g.property
      rw [← hA] at hg
      have ha : A = 1 := Units.ext (integral_identity_isolated A.val hg)
      exact Subtype.ext (hA.symm.trans (by rw [ha, map_one]; rfl))
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hw i)

theorem integralGL_disjoint_translates (n : ℕ) :
    ∃ Ω : Set (GL (Fin n) ℝ), IsOpen Ω ∧ 1 ∈ Ω ∧
      Pairwise (fun g h : GL (Fin n) ℤ =>
        Disjoint ((· * integralGLMap n g) '' Ω) ((· * integralGLMap n h) '' Ω)) := by
  obtain ⟨Ω,ho,h1,hd⟩ := exists_open_disjoint_right_translates (integralGL n)
  refine ⟨Ω,ho,h1,?_⟩
  intro g h hne
  exact hd (i := ⟨integralGLMap n g,g,rfl⟩) (j := ⟨integralGLMap n h,h,rfl⟩)
    (fun e => hne (integralGLMap_injective n (congrArg Subtype.val e)))

end Matrices
