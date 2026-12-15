module

public import Matrices.SylvesterBox

@[expose] public section


namespace Matrices
open Matrix Finset
noncomputable section

abbrev ShiftTriple (k l : ℕ) :=
  Matrix (Fin k) (Fin k) ℤ × Matrix (Fin l) (Fin l) ℤ × Matrix (Fin k) (Fin l) ℤ

variable {k l : ℕ}

def shiftTriple (x : Fin (shiftDim k l) → ℤ) (t : ℤ) : ShiftTriple k l :=
  (shiftB x,shiftD x + t • (1 : Matrix (Fin l) (Fin l) ℤ),shiftZ x)

def smallOrder (Q : ℕ) (u : ShiftTriple k l) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d * Q ≤ (sylvesterMatrix u.1 u.2.1).det.natAbs ∧
    ∃ X : Matrix (Fin k) (Fin l) ℤ, X * u.2.1 - u.1 * X = d • u.2.2

def tripleBox (L : ℕ) (u : ShiftTriple k l) : Prop :=
  (∀ i j, (u.1 i j).natAbs ≤ L) ∧ (∀ i j, (u.2.1 i j).natAbs ≤ L) ∧
    (∀ i j, (u.2.2 i j).natAbs ≤ L)

theorem shiftTriple_surj (hl : 0 < l) {L : ℕ} (u : ShiftTriple k l) (h : tripleBox L u) :
    ∃ x ∈ Fintype.piFinset (fun _ : Fin (shiftDim k l) => Icc (-(2*L:ℤ)) (2*L)),
      ∃ t ∈ Icc (-(2*L:ℤ)) (-(2*L:ℤ)+(↑(4*L+1:ℕ):ℤ)), shiftTriple x t = u := by
  obtain ⟨B,C,Z⟩ := u
  obtain ⟨hB,hC,hZ⟩ := h
  let i : Fin l := ⟨0,hl⟩
  let t := C i i
  have ht : t.natAbs ≤ L := hC i i
  let D := C - t • (1 : Matrix (Fin l) (Fin l) ℤ)
  have hz (a : Fin l) (ha : a.val = 0) : D a a = 0 := by
    obtain rfl := Fin.ext (show a.val = i.val from ha)
    simp only [D,t,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,sub_self]
  have hD (a b : Fin l) : (D a b).natAbs ≤ 2*L := by
    by_cases hab : a = b
    · subst b
      simp only [D, Matrix.sub_apply,Matrix.smul_apply, Matrix.one_apply_eq,smul_eq_mul,mul_one]
      have := hC a a
      change (C a a).natAbs ≤ _ at this
      omega
    · simp only [D,Matrix.sub_apply,Matrix.smul_apply, Matrix.one_apply_ne hab,smul_zero,sub_zero]
      exact (hC a b).trans (show L ≤ 2*L by omega)
  refine ⟨shiftEncode B D Z, Fintype.mem_piFinset.mpr ?_,t,mem_Icc.mpr (by omega),?_⟩
  · intro j
    rw [mem_Icc]
    have hx : (shiftEncode B D Z j).natAbs ≤ 2*L := by
      unfold shiftEncode
      cases (Fintype.equivFin (ShiftCoord k l)).symm j with
      | inl a => exact (hB _ _).trans (by omega)
      | inr a =>
        cases a with
        | inl p => exact hD _ _
        | inr p => exact (hZ _ _).trans (by omega)
    omega
  · obtain ⟨hb,hd,hh⟩ := shiftEncode_recover B D Z hz
    rw [shiftTriple,hb,hd,hh,show D + t • (1 : Matrix (Fin l) (Fin l) ℤ) = C from sub_add_cancel _ _]

theorem sylvester_triple_count (k l j : ℕ) (hm : 0 < k*l) (hj : 0 < j) :
    ∃ c N₀ : ℕ, ∀ {K L Q : ℕ}, 0 < K → N₀ ≤ 4*L+1 → K^2 ≤ 4*L+1 → 4*L+1 ≤ K^j →
      (K^2)^((k*l+1).choose 2) < Q →
      ∀ s : Finset (ShiftTriple k l), (∀ u ∈ s, tripleBox L u ∧ smallOrder Q u) →
      s.card * K ≤ c * (4*L+1) ^ (k*k+l*l+k*l) := by
  classical
  obtain ⟨c,N₀,hc⟩ := sylvester_box_estimate k l j hm hj
  refine ⟨c,N₀,?_⟩
  intro K L Q hK hN hk hn hQ s hs
  have hl := Nat.pos_of_mul_pos_left hm
  let S := Icc (-(2*L:ℤ)) (2*L)
  let a := -(2*L:ℤ)
  let A := Fintype.piFinset fun _ : Fin (shiftDim k l) => S
  let t (x : Fin (shiftDim k l) → ℤ) :=
    (Icc a (a+(↑(4*L+1:ℕ):ℤ))).filter (fun b => shiftTriple x b ∈ s)
  have hsub : s ⊆ A.biUnion (fun x => (t x).image (shiftTriple x)) := by
    intro u hu
    obtain ⟨x,hx,b,hb,rfl⟩ := shiftTriple_surj hl u (hs u hu).1
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hu⟩,rfl⟩⟩
  have hd : shiftDim k l + 1 = k*k + l*l + k*l := by
    rw [shiftDim_eq k l hl]
    have := Nat.mul_pos hl hl
    omega
  rw [← hd]
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card hsub).trans
    (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))))) ?_
  apply hc hK hN hk hn hQ S (by unfold S; rw [Int.card_Icc]; omega)
    (fun b hb => by have := mem_Icc.mp hb; omega) t a
  · exact fun _ _ => filter_subset _ _
  · exact fun x _ b hb => (hs _ (mem_filter.mp hb).2).2

end
end Matrices
