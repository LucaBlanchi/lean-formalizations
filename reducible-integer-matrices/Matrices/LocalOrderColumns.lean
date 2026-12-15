module

public import Matrices.LocalOrderDegree
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dual.Basis

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset

variable {a d m : ℕ} {O : Type} [CommRing O]

/-- Matrix with prescribed columns, viewed on the underlying integer module. -/
def columns (g : Fin a → Fin a → O) : Module.End ℤ (Fin a → O) :=
  { toFun := fun x => ∑ j,x j • g j
    map_add' := fun x y => by simp [add_smul,sum_add_distrib]
    map_smul' := fun z x => by
      simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
      exact sum_congr rfl fun j _ => smul_assoc _ _ _ }

def columnEntry (b : Fin d → Fin a → O) (i : Fin a × Fin d) : Module.End ℤ (Fin a → O) :=
  { toFun := fun x => x i.1 • b i.2
    map_add' := fun x y => by simp [add_smul]
    map_smul' := fun z x => smul_assoc z (x i.1) (b i.2) }

def scalarEntry (z : O) : Module.End ℤ (Fin a → O) :=
  { toFun := fun x => z • x
    map_add' := fun _ _ => smul_add _ _ _
    map_smul' := fun n x => smul_comm z n x }

theorem columnEntry_identity (b : Fin d → Fin a → O)
    (hs : Submodule.span O (Set.range b) = ⊤) :
    ∃ z : Fin a × Fin d → O,∑ i,(columnEntry b i).comp (scalarEntry (z i)) = LinearMap.id := by
  classical
  have hh (j : Fin a) : Pi.single j (1 : O) ∈ Submodule.span O (Set.range b) := by
    rw [hs]; trivial
  choose v hv using fun j => (Submodule.mem_span_range_iff_exists_fun O).mp (hh j)
  refine ⟨fun i => v i.1 i.2,?_⟩
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply,Fintype.sum_prod_type,LinearMap.id_apply]
  have he (j : Fin a) : ∑ i : Fin d,
      (columnEntry b (j,i)).comp (scalarEntry (v j i)) x = x j • (Pi.single j (1 : O)) := by
    rw [← hv j,Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    change (v j i * x j) • b i = x j • v j i • b i
    rw [mul_comm,mul_smul]
  simp_rw [he]
  ext l
  simp [Finset.sum_apply,Pi.single_apply]

theorem columnEntry_primitive (b : Fin d → Fin a → O)
    (hs : Submodule.span O (Set.range b) = ⊤) (e : Fin m ≃ Fin a × Fin d)
    (c : Basis (Fin d) ℤ (Fin a → O)) {p : ℕ} (hp : p.Prime) :
    MvPolynomial.map (Int.castRingHom (ZMod p))
      (determinantForm fun i => LinearMap.toMatrix c c (columnEntry b (e i))) ≠ 0 := by
  obtain ⟨z,hz⟩ := columnEntry_identity b hs
  apply determinantForm_primitive _ (fun i => LinearMap.toMatrix c c (scalarEntry (z (e i)))) _ _ _ hp
  · intro i j
    rw [Commute,SemiconjBy,← LinearMap.toMatrix_comp c c c,← LinearMap.toMatrix_comp c c c]
    congr 1
    apply LinearMap.ext
    intro x
    change (z (e j) * x (e i).1) • b (e i).2 = z (e j) • x (e i).1 • b (e i).2
    rw [mul_smul]
  · intro i j
    rw [Commute,SemiconjBy,← LinearMap.toMatrix_comp c c c,← LinearMap.toMatrix_comp c c c]
    congr 1
    exact LinearMap.ext fun x => smul_comm (z (e i)) (z (e j)) x
  · simp only [← LinearMap.toMatrix_comp c c c,← map_sum]
    rw [e.sum_comp (fun i => (columnEntry b i).comp (scalarEntry (z i))),hz,
      LinearMap.toMatrix_id]

end
end Matrices.LocalOrder
