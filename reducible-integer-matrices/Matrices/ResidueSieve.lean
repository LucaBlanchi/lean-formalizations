module

public import Matrices.ResidueBox
public import Matrices.ResidueCRT
public import Mathlib.Tactic.GCongr

@[expose] public section


namespace Matrices
open Finset Matrix

/-- Independent local restrictions yield a uniform sieve bound in every sufficiently large box. -/
theorem residue_box_sieve {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] (q : ι → ℕ) (hq : ∀ i,q i ≠ 0)
    (hc : Pairwise fun i j => (q i).Coprime (q j))
    (a : (i : ι) → Finset (Matrix α β (ZMod (q i))))
    {δ : ℝ} (hδ : ∀ i, (a i).card/(q i:ℝ)^(Fintype.card α*Fintype.card β) ≤ δ)
    (s : Finset (Matrix α β ℤ)) (R : α → β → ℝ)
    (hR : ∀ i j, ((∏ i,q i:ℕ):ℝ) ≤ R i j)
    (hs : ∀ A ∈ s, ∀ i j, |(A i j:ℝ)| ≤ R i j)
    (ha : ∀ A ∈ s, ∀ i, A.map (Int.castRingHom (ZMod (q i))) ∈ a i) :
    (s.card:ℝ) ≤ δ^(Fintype.card ι)*3^(Fintype.card α*Fintype.card β)*∏ i,∏ j,R i j := by
  classical
  let Q := ∏ i,q i
  have hQ : 0 < Q := prod_pos fun i _ => Nat.pos_of_ne_zero (hq i)
  let : NeZero Q := ⟨hQ.ne'⟩
  let good : Set (Matrix α β (ZMod Q)) :=
    {A | ∀ i,matrixCRTEquiv q hq hc A i ∈ a i}
  let : Fintype good := Fintype.ofFinite _
  let b := good.toFinset
  have hb : b.card = Nat.card good := by rw [Nat.card_eq_fintype_card,Set.toFinset_card]
  have hd : (b.card:ℝ)/(Q:ℝ)^(Fintype.card α*Fintype.card β) ≤ δ^(Fintype.card ι) := by
    rw [hb]
    exact allowedMatrixCRT_density q hq hc a hδ
  have he := matrix_residue_density_bound Q hQ b s R hR hs (by
    intro A hA
    apply Set.mem_toFinset.mpr
    intro i
    rw [matrixCRTEquiv_intCast]
    exact ha A hA i)
  have h0 (i j) : 0 ≤ R i j := (Nat.cast_nonneg Q).trans (hR i j)
  have hn : 0 ≤ (3:ℝ)^(Fintype.card α*Fintype.card β)*(∏ i,∏ j,R i j) := by
    apply mul_nonneg (by positivity)
    exact prod_nonneg fun i _ => prod_nonneg fun j _ => h0 i j
  calc
    _ ≤ ((b.card:ℝ)/(Q:ℝ)^(Fintype.card α*Fintype.card β))*
        ((3:ℝ)^(Fintype.card α*Fintype.card β)*(∏ i,∏ j,R i j)) := by
      simpa only [mul_assoc] using he
    _ ≤ δ^(Fintype.card ι)*((3:ℝ)^(Fintype.card α*Fintype.card β)*(∏ i,∏ j,R i j)) :=
      mul_le_mul_of_nonneg_right hd hn
    _ = _ := by ring

end Matrices
