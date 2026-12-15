module

public import Matrices.PrescribedCovariance

@[expose] public section

namespace Matrices.Prescribed.Factors
open Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {n r : ℕ} (F : Factors n r) (w : Columns n r)

/-- Rational matrices occurring after reduction to the primary flag with fixed diagonal. -/
def Allowed (M : BMat (F.dims w)) :=
  BlockData (F.dims w) M (F.standardBlock w) ∧
  ∀ l x,aeval M (F.flagPoly (cut w l)) *ᵥ x = 0 ↔ Prefix (F.dims w) l x

theorem allowed_rotate {T : ℝ} (a : F.Inputs w T) (d : BlockGL (F.dims w) ℚ)
    (v : blockUnipotent (F.dims w) ℚ)
    (hd : ∀ i,(d i).val * F.standardBlock w i = F.standardBlock w i * (d i).val) :
    F.Allowed w (rotate (F.dims w) (inputMatrix a)
      (inputGL a * (blockPair (F.dims w) d v)⁻¹)) := by
  rw [rotate_comp]
  refine ⟨data_rotate _ (input_data a) d v hd,?_⟩
  rw [input_rotate]
  exact fun l => rotate_prefix _ (F.conjugated_flag a.val _ _ l) _
    (data_inv_par _ d v).1 (data_par _ d v).1

theorem allowed_aeval {M : BMat (F.dims w)} (hM : F.Allowed w M)
    (s : Fin (countActive w)) :
    aeval (unpackBlock M s s) (F.p (primary w s)) = 0 := by
  rw [hM.1.2,standardBlock_zero]

theorem allowed_adjacent {M : BMat (F.dims w)} (hM : F.Allowed w M)
    {T : ℝ} (a : F.Inputs w T)
    {s t : Fin (countActive w)} (hst : t.val = s.val+1)
    (hi : primary w s = primary w t) :
    Function.Injective (interProjection (F.irred (primary w s)).separable
      (F.allowed_aeval w hM s)
      (show aeval (unpackBlock M t t) (F.p (primary w s)) = 0 from
        by rw [hi]; exact F.allowed_aeval w hM t)
      (unpackBlock M s t)).mulVec := by
  refine pair_projection (q:=F.flagPoly (cut w s.val)) hM.1.1 hst _ _ _ ?_ ?_
  · intro x hx
    exact (hM.2 s.val x).mpr hx
  intro x hx
  rw [← F.flagPoly_step a.val (F.inputs_prop w T a).2.2 hst hi] at hx
  exact (hM.2 t.val x).mp hx t le_rfl

end
end Matrices.Prescribed.Factors
