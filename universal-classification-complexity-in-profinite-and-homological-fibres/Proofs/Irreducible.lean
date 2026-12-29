module

public import Proofs.Comm
public import Proofs.Encoding

@[expose] public noncomputable section

namespace ProfiniteFibres.Line

variable {n : ℕ}

lemma shear (x : V) (k : ℕ) :
    rho n (tr n ^ k) x = vec (x 0 + k*M n*x 1) (x 1) := by
  induction k with
  | zero => funext i; fin_cases i <;> simp
  | succ k ih =>
    rw [pow_succ',map_mul,LinearEquiv.mul_apply,ih]
    simp [rho,tr,gen,shift_apply,M]
    ring_nf

lemma vertical {U : Submodule ℚ V} {x : V} (hx : x ∈ U) (hne : x 1 ≠ 0)
    {k : ℕ} (hk : k ≠ 0) (hy : rho n (tr n ^ k) x ∈ U) :
    rep none ∈ U := by
  have ha : (k:ℚ) ≠ 0 := by exact_mod_cast hk
  have hb := (M_pos n).ne'
  have he : rep none = (k*M n*x 1)⁻¹ • (rho n (tr n ^ k) x - x) := by
    rw [shear]; funext i
    fin_cases i <;> simp [rep]; field_simp
  rw [he]; exact U.smul_mem _ (U.sub_mem hy hx)

lemma any_line {U : Submodule ℚ V} {x : V} (hx : x ∈ U) (hne : x ≠ 0)
    {k : ℕ} (hk : k ≠ 0) (hy : rho n (tr n ^ k) x ∈ U) :
    rep none ∈ U := by
  by_cases h : x 1 = 0
  · have hh : x 0 ≠ 0 := fun he => hne (by funext i; fin_cases i <;> assumption)
    have he : rep none = (x 0)⁻¹ • x := by
      funext i; fin_cases i <;> simp [rep,h,hh]
    rw [he]; exact U.smul_mem _ hx
  exact vertical hx h hk hy

lemma hereditary (hn : 2 ≤ n) : Hereditary (rho n) := by
  intro K _ U hi
  by_cases hh : U = ⊥
  · exact Or.inl hh
  right
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
  let k := K.normalCore.index
  have hk : k ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have h (g : W n) : rho n g (rep none) ∈ U := by
    let V' := U.comap (rho n g).toLinearMap
    let y := rho n g⁻¹ x
    have hy : y ∈ V' := by
      change rho n g (rho n g⁻¹ x) ∈ U
      rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
      exact hx
    have hn' : y ≠ 0 := (map_ne_zero_iff _ (rho n g⁻¹).injective).mpr hne
    apply any_line (U:=V') (n:=n) hy hn' hk
    change rho n g (rho n _ (rho n g⁻¹ x)) ∈ U
    rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul]
    apply hi _ _ _ hx
    exact K.normalCore_le ((inferInstance : K.normalCore.Normal).conj_mem _ (K.normalCore.pow_index_mem _) g)
  have he₀ : rep none ∈ U := by simpa using h 1
  let j : Fin n := ⟨0,by omega⟩
  have he : vec (mark (j,true)) 1 ∈ U := by
    simpa [rho,gen,leg_apply,rep,mark] using h (FreeGroup.of (some j))
  apply top_unique
  intro z _
  have hz : z = (z 0 - z 1 * mark (j,true)) • rep none + z 1 • vec (mark (j,true)) 1 := by
    funext i; fin_cases i <;> simp [rep]
  rw [hz]; exact U.add_mem (U.smul_mem _ he₀) (U.smul_mem _ he)

theorem scheme (hn : 2 ≤ n) : Scheme (sigma n) :=
  ⟨rho n,compatibility,hereditary hn,J,inferInstance,P,image_faithful n,comm_eq hn⟩

end ProfiniteFibres.Line
