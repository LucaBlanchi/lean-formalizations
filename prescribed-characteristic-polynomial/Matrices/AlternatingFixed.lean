module

public import Matrices.AlternatingShellData

@[expose] public section

namespace Matrices
open Matrix Module Submodule
noncomputable section

variable {n r : ℕ}

def alternatingShellConst (n r : ℕ) : ℕ := ((2*(2*r)+1)^r)^n * (5^r)^r

theorem alternating_fixed_size {T : ℝ} (ht : 0 ≤ T) (s : Finset (IntSquare n))
    (ha : ∀ A ∈ s, AlternatingMatrix A ∧ IntEntryBound T A)
    (hr : ∀ A ∈ s, finrank ℚ (alternatingSupport A) = r)
    (m : Fin r → ℕ) (hm : Monotone m)
    (hs : ∀ A (h : A ∈ s), (altPlace A (hr A h)).shell = m) :
    s.card * 2^altShearPower m ≤ alternatingShellConst n r *
      2^(n * ∑ i, m i + altCoeffPower (altBudget n r T) m) := by
  let t := altBudget n r T
  let P (a : s) := altPlace a.val (hr _ a.property)
  have he (a : s) : (P a).shell = m := hs _ a.property
  have hh (a : s) : ∃ Z : IntSquare r, AlternatingMatrix Z ∧
      a.val = (P a).basis.B * Z * (P a).basis.Bᵀ ∧
      ∀ i j, |(Z i j : ℝ)| ≤ 2*(2:ℝ)^(t-(m i+m j)) := by
    obtain ⟨hal,hb⟩ := ha _ a.property
    have hu := (altPlace_factor hal (hr _ a.property) ht hb).2
    rw [hs _ a.property] at hu
    exact hu
  choose Z hz hf hb using hh
  let encode : s × AltShear m → AltFrameBox n m × AltCoeffBox t m := fun a =>
    (fun j i => ⟨_,mem_intInterval.mpr ((P a.1).shear_bound (he a.1) a.2 i j)⟩,
      altCoeffEncode (Z a.1) (hb a.1))
  have hi : Function.Injective encode := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have hx : (P a).basis.B * altShearMatrix x = (P b).basis.B * altShearMatrix y := by
      ext i j
      exact congrArg Subtype.val (congrFun (congrFun (congrArg Prod.fst h) j) i)
    obtain ⟨hp,hxy⟩ := AltSpace.shear_inj hm hx
    have hez := altCoeffEncode_inj (hz a) (hz b) (hz := hb a) (hw := hb b) (congrArg Prod.snd h)
    refine Prod.ext (Subtype.ext ?_) hxy
    change a.val = b.val
    exact (hf a).trans (by rw [hp,hez]; exact (hf b).symm)
  have hc := Fintype.card_le_of_injective encode hi
  rw [Fintype.card_prod,Fintype.card_coe,altShear_card,Fintype.card_prod] at hc
  refine hc.trans ((Nat.mul_le_mul (altFrameBox_card n m) (altCoeffBox_card t m)).trans_eq ?_)
  rw [pow_add 2,alternatingShellConst]
  unfold t
  ring

end
end Matrices
