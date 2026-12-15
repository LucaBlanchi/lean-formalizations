module

public import Matrices.PrimaryWitness
public import Matrices.CoprimeFlagHeight
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

@[expose] public section


namespace Matrices
open Polynomial Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {A : Module.End K V} {f : K[X]} {m r : ℕ}

theorem primary_range_lower (hf : Irreducible f) (hmin : minpoly K A = f ^ m)
    (hr : r < m) :
    (m-r) * f.natDegree ≤ finrank K (LinearMap.range (aeval A (f ^ r))) := by
  obtain ⟨x,hx,hy⟩ := exists_primary_witness hf (by omega) hmin
  let y := (aeval A f ^ r) x
  have he : (aeval A f ^ (m-r)) y = 0 := by
    unfold y
    rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hr.le]
    exact hx
  have hn : (aeval A f ^ (m-r-1)) y ≠ 0 := by
    unfold y
    rw [← Module.End.mul_apply, ← pow_add, show m-r-1+r=m-1 by omega]
    exact hy
  have hi := primary_orbit_linearIndependent hf he hn
  refine le_trans (le_of_eq ((finrank_span_eq_card hi).trans (Fintype.card_fin _)).symm) ?_
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨(A ^ i.val) x,?_⟩
  have hc : Commute (aeval A f) A := by simpa using (Commute.all f X).map (aeval A)
  unfold y
  rw [map_pow, ← Module.End.mul_apply, (hc.pow_left r |>.pow_right i.val).eq,
    Module.End.mul_apply]

theorem cyclic_primary_kernel (hf : Irreducible f) (hmin : minpoly K A = f ^ (m+2))
    (hd : finrank K V = (m+2)*f.natDegree) :
    LinearMap.ker (aeval A f) = LinearMap.range (aeval A (f ^ (m+1))) ∧
    finrank K (LinearMap.ker (aeval A f)) = f.natDegree := by
  have hle : LinearMap.range (aeval A (f ^ (m+1))) ≤ LinearMap.ker (aeval A f) := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul, ← pow_succ',
      ← hmin, minpoly.aeval]
    rfl
  have h₁ := primary_range_lower hf hmin (r := m+1) (by omega)
  have h₂ := primary_range_lower hf hmin (r := 1) (by omega)
  rw [show m+2-(m+1)=1 by omega, one_mul] at h₁
  rw [show m+2-1=m+1 by omega, pow_one] at h₂
  have h₃ := (aeval A f).finrank_range_add_finrank_ker
  rw [hd, show (m+2)*f.natDegree=(m+1)*f.natDegree+f.natDegree from Nat.succ_mul (m+1) _] at h₃
  have h₄ := Submodule.finrank_mono hle
  exact ⟨(Submodule.eq_of_le_of_finrank_le hle (by omega)).symm, by omega⟩

theorem cyclic_flag_height {n : ℕ} {T : ℝ} {M : Matrix (Fin n) (Fin n) ℤ}
    {g : ℚ[X]} (hT : 0 ≤ T) (hM : ∀ i j, |(M i j : ℝ)| ≤ T)
    (hg : g.Monic) (hi : Irreducible g)
    (hchar : (M.map (Int.castRingHom ℚ)).charpoly = g ^ (m+2))
    (hmin : minpoly ℚ (M.map (Int.castRingHom ℚ)) = g ^ (m+2)) :
    let W := LinearMap.ker (aeval (M.map (Int.castRingHom ℚ)).toLin' g)
    finrank ℚ W = g.natDegree ∧
      rationalHeight W ≤ flagHeightConstant n * T ^ (g.natDegree * ((m+1)*g.natDegree)) := by
  have hd := congrArg natDegree hchar
  rw [Matrix.charpoly_natDegree_eq_dim, natDegree_pow] at hd
  rw [← Matrix.minpoly_toLin'] at hmin
  obtain ⟨hw,hr⟩ := cyclic_primary_kernel hi hmin (by rw [finrank_pi]; exact hd)
  have hh := rational_factor_height_uniform hT hM (hg.pow (m+1))
    (by rw [hchar]; exact pow_dvd_pow _ (by omega))
  dsimp only at hh
  rw [← hw, hr, natDegree_pow] at hh
  exact ⟨hr,hh⟩

end Matrices
