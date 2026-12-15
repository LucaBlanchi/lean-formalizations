module

public import Matrices.PrescribedAdeleWindow
public import Matrices.PrescribedAdeleJac
public import Matrices.AdelicAdditivePrincipalIntegral

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def IntegralEntries (X : Matrix ι ι (FinRing ℚ)) :=
  ∀ i j,X i j ∈ finInt ℚ

omit [DecidableEq ι] in
theorem IntegralEntries.mul {X Y : Matrix ι ι (FinRing ℚ)}
    (hx : IntegralEntries X) (hy : IntegralEntries Y) : IntegralEntries (X*Y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ (fun k _ => Subring.mul_mem _ (hx i k) (hy k j))

abbrev Ambient (ι : Type) [Fintype ι] [DecidableEq ι] :=
  GL ι ℝ × GL ι (FinRing ℚ)

def ambientPrincipal (ι : Type) [Fintype ι] [DecidableEq ι] : GL ι ℚ →* Ambient ι :=
  (GeneralLinearGroup.map (algebraMap ℚ ℝ)).prod (GeneralLinearGroup.map (algebraMap ℚ (FinRing ℚ)))

def smallAmbient (n : ℕ) (g : Ambient ι) :=
  g.1.val ∈ window (n+1 : ℝ) ∧ IntegralEntries g.2.val ∧ IntegralEntries g.2.inv

theorem smallAmbient_bound {n : ℕ} {g h : Ambient ι} (hg : smallAmbient n g)
    (hh : smallAmbient n h) (d : GL ι ℚ) (hd : ambientPrincipal ι d = g⁻¹ * h) (i j : ι) :
    ∃ z : ℤ, (z : ℚ) = d.val i j ∧ |z| ≤ ((n : ℤ)+1)^2 := by
  have he : IntegralEntries (ambientPrincipal ι d).2.val := by rw [hd];exact hg.2.2.mul hh.2.1
  obtain ⟨t,ht⟩ := (additive_diagonal_integral (R:=𝓞 ℚ) (K:=ℚ) (d.val i j)).mp (he i j)
  let z := Rat.ringOfIntegersEquiv t
  have hz : (z : ℚ) = d.val i j := (Rat.ringOfIntegersEquiv_apply_coe _).trans ht
  refine ⟨z,hz,?_⟩
  have h := (frob_entry (ambientPrincipal ι d).1.val i j)
  rw [hd] at h
  have hi : frob g.1.inv ≤ n+1 := by rw [show g.1.inv = g.1.val⁻¹ from
    (Matrix.inv_eq_left_inv g.1.inv_val).symm];exact hg.1.2
  have hb : |(algebraMap ℚ ℝ) (d.val i j)| ≤ ((n:ℝ)+1)^2 := by
    change |(ambientPrincipal ι d).1.val i j| ≤ _
    rw [hd,sq]
    exact h.trans ((frob_mul_le g.1.inv _).trans
      (mul_le_mul hi hh.1.1 (frob_nonneg _) (by positivity)))
  rw [← hz] at hb
  apply (Int.cast_le (R:=ℝ)).mp
  simpa using hb

end
end Matrices.Prescribed
