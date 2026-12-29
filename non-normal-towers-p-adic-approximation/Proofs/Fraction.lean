module

public import Proofs.Gruenberg

@[expose] public noncomputable section

namespace NonNormalTower.Mapping

variable {A : ℕ}

lemma slide (A n : ℕ) (z : ℤ) :
    t A ^ n * x A ^ z = x A ^ ((A : ℤ)^n*z) * t A ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he (v : ℤ) : t A * x A ^ v = x A ^ ((A:ℤ)*v) * t A := by
      rw [← mul_inv_eq_iff_eq_mul,← conj_zpow,rel,mul_inv_cancel_right,zpow_mul,zpow_natCast]
    rw [pow_succ', mul_assoc, ih, ← mul_assoc,he,pow_succ',mul_assoc,mul_assoc]

lemma back (A n : ℕ) (z : ℤ) :
    x A^z * (t A^n)⁻¹ = (t A^n)⁻¹ * x A^((A:ℤ)^n*z) := by
  rw [eq_inv_mul_iff_mul_eq,← mul_assoc,slide,mul_inv_cancel_right]

lemma fraction (g : Bg A) :
    ∃ (i j : ℕ) (z : ℤ), g = (t A^i)⁻¹ * x A^z * t A^j := by
  let H : Subgroup (Bg A) :=
    { carrier := {g | ∃ (i j : ℕ) (z : ℤ), g = (t A^i)⁻¹ * x A^z * t A^j}
      one_mem' := ⟨0,0,0,by simp⟩
      inv_mem' := by
        rintro _ ⟨i,j,z,rfl⟩
        exact ⟨j,i,-z,by group⟩
      mul_mem' := by
        rintro _ _ ⟨i,j,z,rfl⟩ ⟨n,m,u,rfl⟩
        refine ⟨n+i,j+m,(A:ℤ)^n*z + (A:ℤ)^j*u,?_⟩
        have h : t A^j*(t A^n)⁻¹ = (t A^n)⁻¹*t A^j :=
          (Commute.inv_right (show Commute (t A^j) (t A^n) from pow_mul_comm (t A) _ _)).eq
        rw [mul_assoc, ← mul_assoc (t A^j), ← mul_assoc (t A^j), h]
        rw [pow_add,pow_add,zpow_add,mul_inv_rev]
        simp only [mul_assoc]
        rw [← mul_assoc (x A^z),back,← mul_assoc (t A^j),slide]
        simp only [mul_assoc] }
  apply PresentedGroup.generated_by (rels A) H _ g
  rintro (_|_)
  · exact ⟨0,0,1,by simp [x]⟩
  · exact ⟨0,1,0,by simp [t]⟩

lemma height_zero {g : Bg A} (h : ht (stable A) g = 0) (hne : g ≠ 1) :
    ∃ (i : ℕ) (z : ℤ), z ≠ 0 ∧ g = (t A^i)⁻¹ * x A^z * t A^i := by
  obtain ⟨i,j,z,rfl⟩ := fraction g
  simp at h
  have he : j = i := by omega
  subst j
  exact ⟨i,z,by intro hz; simp [hz] at hne,rfl⟩

end NonNormalTower.Mapping
