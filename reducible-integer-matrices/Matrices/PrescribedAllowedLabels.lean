module

public import Matrices.PrescribedAllowed
public import Matrices.AdelicAdditiveStandardOffset

@[expose] public section

namespace Matrices.Prescribed.Factors
open Matrix Polynomial
noncomputable section
set_option maxHeartbeats 1300000
variable {n r : ℕ} (F : Factors n r) (w : Columns n r)
  {s t j l : Fin (countActive w)}

abbrev AllowedMatrix := {M : BMat (F.dims w) // F.Allowed w M}

abbrev Label (s t : Fin (countActive w)) :=
  {Z : Matrix (Fin (F.dims w s)) (Fin (F.dims w t)) ℚ //
    (primary w s = primary w t →
      Z * F.standardBlock w t = F.standardBlock w s * Z ∧ Function.Injective Z.mulVec)
    ∧ (primary w s ≠ primary w t → Z = 0)}

theorem allowed_label {T : ℝ} (a : F.Inputs w T) (M : F.AllowedMatrix w)
    (hst : t.val = s.val+1) :
    ∃ z : F.Label w s t, unpackBlock M.val s t - z.val ∈
      LinearMap.range (sylvester (F.standardBlock w s) (F.standardBlock w t)) := by
  by_cases hi : primary w s = primary w t
  · have hB := F.allowed_aeval w M.property s
    have hC : aeval (unpackBlock M.val t t) (F.p (primary w s)) = 0 :=
      by rw [hi]; exact F.allowed_aeval w M.property t
    have hf := (F.irred (primary w s)).separable
    let Z := interProjection hf hB hC (unpackBlock M.val s t)
    refine ⟨⟨Z,fun _ => ⟨?_,F.allowed_adjacent w M.property a hst hi⟩,
      fun h => (h hi).elim⟩,?_⟩
    · rw [← M.property.1.2 t,← M.property.1.2 s]
      exact interProjection_commutes hf hB hC _
    change unpackBlock M.val s t - Z ∈ LinearMap.range (sylvester (F.standardBlock w s) (F.standardBlock w t))
    rw [← M.property.1.2 t,← M.property.1.2 s]
    exact Submodule.sub_projection_mem (sylvester_complement hf hB hC).symm _
  exact ⟨⟨0,fun h => (hi h).elim,fun _ => rfl⟩,F.standard_sylvester_surjective w hi _⟩

theorem label_offset (hsj : s < j) (hjl : j < l) (y : F.Label w s t) (z : F.Label w j l) :
    OffsetStep (F.standardBlock w s) (F.standardBlock w t) (F.standardBlock w j)
      (F.standardBlock w l) y.val z.val :=
  F.standard_offset w hsj hjl t y.val z.val z.property.1

end
end Matrices.Prescribed.Factors
