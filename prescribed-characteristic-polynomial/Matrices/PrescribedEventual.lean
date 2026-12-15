module

public import Matrices.PrescribedUniform
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace Matrices.Prescribed
open Finset Filter Polynomial
noncomputable section

def EventualTypeBound (n : ℕ) : Prop :=
  ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ {r : ℕ} (F : Factors n r) (w : Columns n r), (typeCount F w T : ℝ) ≤
      C * T^(exponent F w) * Real.log (2*T)^b *
        ∏ i, (((orderIndex (F.p i)).divisors.card : ℝ)^b)

theorem box_family_mono {n : ℕ} {S T : ℝ} (h : T ≤ S) (P : Mat n → Prop) :
    family .box T P ⊆ family .box S (fun _ => True) := by
  intro A hA
  obtain ⟨hA,_⟩ := mem_family.mp hA
  apply mem_family.mpr
  refine ⟨⟨?_,?_⟩,trivial⟩
  · intro i j
    obtain ⟨z,hz,hb⟩ := hA.1 i j
    exact ⟨z,hz,hb.trans h⟩
  · intro hb
    cases hb

theorem Factors.divisor_product_one_le {n r : ℕ} (F : Factors n r) (b : ℕ) :
    1 ≤ ∏ i, (((orderIndex (F.p i)).divisors.card : ℝ)^b) := by
  apply Finset.one_le_prod₀
  intro i _
  apply one_le_pow₀
  have h : 0 < orderIndex (F.p i) := by
    let : Fact (Irreducible (F.p i)) := ⟨F.irred i⟩
    exact orderIndex_pos (F.monic i) (F.integral i)
  have he : 1 ∈ (orderIndex (F.p i)).divisors := by
    exact Nat.mem_divisors.mpr ⟨one_dvd _,h.ne'⟩
  exact_mod_cast (Finset.card_pos.mpr ⟨1,he⟩)

theorem EventualTypeBound.typeBound {n : ℕ} (h : EventualTypeBound n) : TypeBound n := by
  obtain ⟨C,b,hC,h⟩ := h
  obtain ⟨S,hS⟩ := Filter.eventually_atTop.mp h
  let R := max S 2
  let M : ℝ := (family .box R (fun _ : Mat n => True)).card
  let L : ℝ := Real.log 4 ^ b
  have hL : 0 < L := pow_pos (Real.log_pos (by norm_num)) _
  have hM : 0 ≤ M := Nat.cast_nonneg _
  let D := C+M/L+1
  have hD : 0 < D := by dsimp [D];positivity
  have hCD : C ≤ D := by
    dsimp [D]
    have hp : 0 ≤ M/L := div_nonneg hM hL.le
    linarith
  refine ⟨D,b,hD,?_⟩
  intro r F w T ht
  let W := T^exponent F w * Real.log (2*T)^b * ∏ i,(((orderIndex (F.p i)).divisors.card:ℝ)^b)
  have hlog : Real.log 4 ≤ Real.log (2*T) := Real.log_le_log (by norm_num) (by linarith)
  have hlog0 : 0 ≤ Real.log (2*T) := Real.log_nonneg (by linarith)
  have hW : L ≤ W := by
    calc
      L ≤ Real.log (2*T)^b := pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hlog b
      _ ≤ T^exponent F w * Real.log (2*T)^b :=
        le_mul_of_one_le_left (pow_nonneg hlog0 _) (one_le_pow₀ (by linarith))
      _ ≤ W := le_mul_of_one_le_right (by positivity) (F.divisor_product_one_le b)
  have he : D * T^exponent F w * Real.log (2*T)^b *
      ∏ i,(((orderIndex (F.p i)).divisors.card:ℝ)^b) = D*W := by dsimp [W];ring
  rw [he]
  by_cases hT : R ≤ T
  · have hb := hS T ((le_max_left S 2).trans hT) F w
    exact hb.trans (by dsimp [W];nlinarith [mul_nonneg (sub_nonneg.mpr hCD) (hL.le.trans hW)])
  · have hc : (typeCount F w T:ℝ) ≤ M := by
      dsimp [typeCount,M]
      exact_mod_cast Finset.card_le_card (box_family_mono (le_of_not_ge hT)
        (fun A => A.charpoly=F.poly ∧ F.profile A=w))
    have hMD : M ≤ D*L := by
      dsimp [D]
      have he : M/L*L=M := div_mul_cancel₀ _ hL.ne'
      nlinarith
    exact hc.trans (hMD.trans (mul_le_mul_of_nonneg_left hW hD.le))

end
end Matrices.Prescribed
