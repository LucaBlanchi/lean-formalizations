module

public import Matrices.LocalOrderColumns
public import Matrices.LocalOrderScreen

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset MvPolynomial
variable {a d m : ℕ} {O : Type} [CommRing O]

def expand (b : Fin d → Fin a → O) (e : Fin m ≃ Fin a × Fin d)
    (t : Fin m → ℤ) (j : Fin a) : Fin a → O :=
  ∑ i,t (e.symm (j,i)) • b i

theorem columns_expand (b : Fin d → Fin a → O) (e : Fin m ≃ Fin a × Fin d)
    (t : Fin m → ℤ) :
    columns (expand b e t) = ∑ i,t i • columnEntry b (e i) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply,← e.symm.sum_comp (fun i => (t i • columnEntry b (e i)) x),
    Fintype.sum_prod_type]
  change ∑ j,x j • expand b e t j = _
  refine sum_congr rfl fun j _ => ?_
  rw [expand,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [e.apply_symm_apply,LinearMap.smul_apply]
  exact smul_comm (x j) (t (e.symm (j,i))) (b i)

def columnForm (b : Fin d → Fin a → O) (e : Fin m ≃ Fin a × Fin d)
    (c : Basis (Fin d) ℤ (Fin a → O)) : MvPolynomial (Fin m) ℤ :=
  determinantForm fun i => LinearMap.toMatrix c c (columnEntry b (e i))

theorem columnForm_eval (b : Fin d → Fin a → O) (e : Fin m ≃ Fin a × Fin d)
    (c : Basis (Fin d) ℤ (Fin a → O)) (t : Fin m → ℤ) :
    eval t (columnForm b e c) = LinearMap.det (columns (expand b e t)) := by
  have he : eval t = eval₂Hom (Int.castRingHom ℤ) t := by ext i <;> simp
  rw [he,columnForm,determinantForm_eval,← LinearMap.det_toMatrix c,columns_expand,map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul]
  ext j k
  simp

theorem column_good_iff {q : ℕ} [NeZero q] (b : Fin d → Fin a → O)
    (e : Fin m ≃ Fin a × Fin d) (c : Basis (Fin d) ℤ (Fin a → O)) (t : Fin m → ℤ) :
    (fun i => (t i : ZMod q)) ∈ goodResidues q (columnForm b e c) ↔
      ¬ (q:ℤ) ∣ LinearMap.det (columns (expand b e t)) := by
  rw [mem_goodResidues,← ZMod.intCast_zmod_eq_zero_iff_dvd,← columnForm_eval b e c]
  let f := Int.castRingHom (ZMod q)
  have he : eval₂Hom f (fun i => (t i : ZMod q)) = f.comp (eval t) := by
    ext i <;> simp [f]
  rw [he]
  rfl

end
end Matrices.LocalOrder
