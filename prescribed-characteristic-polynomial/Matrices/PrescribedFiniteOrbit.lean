module

public import Matrices.PrescribedFiniteNormalize
public import Matrices.PrescribedFiniteLabels
public import Matrices.PrescribedFiniteRight

@[expose] public section

namespace Matrices.Prescribed.FinCoords
open NumberField Matrix Module LocalOrder MeasureTheory
open scoped ENNReal
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n a k N : ℕ} (e : FinCoords K n a)
    (P : PowerOrder (𝓞 K) k)

theorem regular_integral {g : FiniteAdelicGL ℚ n} (hg : e.regular g P) :
    g.inv ∈ (integralMatrixMap ℚ n).range ∧
    P.R.toAddSubgroup.index • g.val ∈ (integralMatrixMap ℚ n).range := by
  rw [integralMatrix_iff,integralMatrix_iff]
  constructor
  · intro x hx
    exact (e.integers _).mp (hg.1 _ ((e.mem_lattice g).mpr ⟨x,hx,rfl⟩))
  intro x hx
  have he := thick_conductor P (e.thick g) hg.2 (e.u x) ((e.integers x).mpr hx)
  change integralVec (g.val *ᵥ e.u.symm (P.R.toAddSubgroup.index • e.u x)) at he
  rwa [map_nsmul,AddEquiv.symm_apply_apply,Matrix.mulVec_smul,← Matrix.smul_mulVec] at he

theorem finite_orbital (hn : a*(k+1) ≤ N) :
    let m := P.R.toAddSubgroup.index
    Dominates (finiteAdelicHaar ℚ n) (finiteAdelicHaar K a) (fun g h => g * e.action h)
      (fun g => e.regular g P) (fun g => e.stable g P)
      ((m : ℝ≥0∞)^(a^2) * m.divisors.card^localExponent N) := by
  let D := {g | e.regular g P}
  let l : D → P.globalSet a := fun g => ⟨finitePull (e.lattice g.val),g.property.2⟩
  refine finite_global_bound _ _ e.continuous_action.measurable P hn
    (integralFiniteGL_compact_open ℚ n).2.measurableSet (finiteAdelicHaar_integral ℚ n)
    (integralFiniteGL_compact_open K a).2.measurableSet (finiteAdelicHaar_integral K a)
    D l ?_ (fun x hx => e.regular_cover x hx)
  intro x y
  refine Iff.trans ?_ (e.lattice_eq x.val y)
  constructor
  · rintro ⟨hy,h⟩
    have hh : finitePull (e.lattice y) = finitePull (e.lattice x.val) := congrArg Subtype.val h
    exact le_antisymm (finite_pull_mono x.property.1 (e.thick _) (e.thick _) hh.ge)
      (finite_pull_mono hy.1 (e.thick _) (e.thick _) hh.le)
  intro h
  have hy : e.regular y P := by unfold regular;rw [← h];exact x.property
  exact ⟨hy,Subtype.ext (congrArg finitePull h.symm)⟩

end
end Matrices.Prescribed.FinCoords
