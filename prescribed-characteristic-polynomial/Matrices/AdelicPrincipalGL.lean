module

public import Matrices.AdelicAdditiveLattice
public import Matrices.AdelicGL
public import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Matrix
noncomputable section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [NumberField K]
    [Algebra R K] [IsFractionRing R K] [IsIntegralClosure R ℤ K]
    [Infinite R] [Ring.HasFiniteQuotients R] (n : ℕ)

abbrev GeneralAdelicGL := (Matrix (Fin n) (Fin n) (AdeleRing R K))ˣ

def principalGLMap : (Matrix (Fin n) (Fin n) K)ˣ →* GeneralAdelicGL R K n :=
  Units.map ((algebraMap K (AdeleRing R K)).mapMatrix).toMonoidHom

def principalGL : Subgroup (GeneralAdelicGL R K n) :=
  (principalGLMap R K n).range

omit [NumberField K] [IsIntegralClosure R ℤ K] [Infinite R] [Ring.HasFiniteQuotients R] in
theorem principalGL_entry_mem (x : principalGL R K n) (i j : Fin n) :
    ((x.val : GeneralAdelicGL R K n).val i j) ∈ AdeleRing.principalSubgroup R K := by
  obtain ⟨y,hy⟩ := x.property
  exact ⟨y.val i j,congrArg (fun z : GeneralAdelicGL R K n => z.val i j) hy⟩

def principalGLEntries (x : principalGL R K n) :
    Fin n → Fin n → AdeleRing.principalSubgroup R K :=
  fun i j => ⟨x.val.val i j,principalGL_entry_mem R K n x i j⟩

omit [NumberField K] [IsIntegralClosure R ℤ K] [Infinite R] [Ring.HasFiniteQuotients R] in
theorem principalGLEntries_continuous : Continuous (principalGLEntries R K n) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply Continuous.subtype_mk
  exact (continuous_apply_apply i j).comp
    ((Units.continuous_val (M := Matrix (Fin n) (Fin n) (AdeleRing R K))).comp continuous_subtype_val)

omit [NumberField K] [IsIntegralClosure R ℤ K] [Infinite R] [Ring.HasFiniteQuotients R] in
theorem principalGLEntries_injective : Function.Injective (principalGLEntries R K n) := by
  intro x y h
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact congrArg Subtype.val (congrFun (congrFun h i) j)

instance principalGL_discrete : DiscreteTopology (principalGL R K n) := by
  let _ := additive_principal_discrete R K
  exact DiscreteTopology.of_continuous_injective (principalGLEntries_continuous R K n)
    (principalGLEntries_injective R K n)

instance principalGL_countable : Countable (principalGL R K n) := by
  have hK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have hM : Countable (Matrix (Fin n) (Fin n) K) := by
    change Countable (Fin n → Fin n → K)
    infer_instance
  have hU : Countable (Matrix (Fin n) (Fin n) K)ˣ :=
    (Units.val_injective (α := Matrix (Fin n) (Fin n) K)).countable
  let f : (Matrix (Fin n) (Fin n) K)ˣ → principalGL R K n :=
    fun x => ⟨principalGLMap R K n x,⟨x,rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨x,y,hy⟩
    exact ⟨y,Subtype.ext hy⟩
  exact Function.Surjective.countable hf

end
end Matrices
