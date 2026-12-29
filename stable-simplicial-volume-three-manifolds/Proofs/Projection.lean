module

public import Proofs.Recover
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

@[expose] public section

namespace JSJLocal

open Matrix Minors

variable {F I : Type*} [Fintype F] [Fintype I] [DecidableEq F] [DecidableEq I] {n : ℕ}

def selectRows (s : Fin n → I) : Matrix (Fin n) I ℤ :=
  Matrix.of (fun j i => if s j = i then 1 else 0)

omit [DecidableEq F] in
theorem select_mul (B : Matrix I F ℤ) (s : Fin n → I) (c : F → Option (Fin n)) :
    selectRows s * (B * paint c) = minor B s c := by
  ext i j
  simp [selectRows, minor, mul_apply, ite_mul]

/-- A maximal compressed minor detects vectors in the saturation of the
integral column span. This is the row restriction needed for torsion. -/
theorem detect [Nonempty I] {B : Matrix I F ℤ} {s : Fin n → I}
    {c : F → Option (Fin n)} (g : Good 1 c) (d : (minor B s c).det ≠ 0)
    (mx : ¬ feasible B 1 (n+1)) (u : I → ℤ)
    (hu : u ∈ LinearMap.range B.mulVecLin) (hv : selectRows s *ᵥ u = 0) : u = 0 := by
  let M := minor B s c
  funext i
  let e : I → ℤ := Pi.single i 1
  let z := (e ᵥ* (B * paint c)) ᵥ* M.adjugate
  let y := M.det • e - z ᵥ* selectRows s
  have H : y ᵥ* (B * paint c) = 0 := by
    unfold y z
    rw [sub_vecMul, smul_vecMul, vecMul_vecMul, select_mul]
    change _ - ((e ᵥ* (B * paint c)) ᵥ* M.adjugate) ᵥ* M = _
    rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, sub_self]
  have hB := recover B s c g d mx y H
  have hz : y ⬝ᵥ u = 0 := by
    obtain ⟨v, rfl⟩ := hu
    change y ⬝ᵥ B *ᵥ v = 0
    rw [dotProduct_mulVec, hB, zero_dotProduct]
  unfold y at hz
  rw [sub_dotProduct, smul_dotProduct, ← dotProduct_mulVec, hv, dotProduct_zero, sub_zero] at hz
  exact by simpa [e] using (smul_eq_zero.mp hz).resolve_left d

theorem card_det {M : Matrix (Fin n) (Fin n) ℤ} (h : M.det ≠ 0) :
    Nat.card ((Fin n → ℤ) ⧸ LinearMap.range M.mulVecLin) = M.det.natAbs := by
  let e := LinearEquiv.ofInjective M.mulVecLin (mulVec_injective_of_det_ne_zero h)
  rw [← Submodule.natAbs_det_equiv _ e]
  change (LinearMap.det M.mulVecLin).natAbs = _
  rw [← toLin'_apply', LinearMap.det_toLin']

theorem detect_torsion [Nonempty I] {B : Matrix I F ℤ} {s : Fin n → I}
    {c : F → Option (Fin n)} (g : Good 1 c) (d : (minor B s c).det ≠ 0)
    (mx : ¬ feasible B 1 (n+1)) {u : I → ℤ}
    {q : ℤ} (hq : q ≠ 0) (hu : q • u ∈ LinearMap.range B.mulVecLin)
    (hv : selectRows s *ᵥ u ∈ LinearMap.range (minor B s c).mulVecLin) :
    u ∈ LinearMap.range B.mulVecLin := by
  obtain ⟨v, h⟩ := hv
  let w := B *ᵥ (paint c *ᵥ v)
  have hw : w ∈ LinearMap.range B.mulVecLin := ⟨_, rfl⟩
  have H : selectRows s *ᵥ w = selectRows s *ᵥ u := by
    unfold w
    rw [mulVec_mulVec v, mulVec_mulVec v, select_mul]
    exact h
  have hx := detect g d mx (q • (u - w))
    (by rw [smul_sub]; exact (LinearMap.range B.mulVecLin).sub_mem hu ((LinearMap.range B.mulVecLin).smul_mem _ hw))
    (by rw [mulVec_smul, mulVec_sub, H, sub_self, smul_zero])
  rwa [sub_eq_zero.mp ((smul_eq_zero.mp hx).resolve_left hq)]

omit [DecidableEq I] in
theorem torsion_card [Nonempty I] {B : Matrix I F ℤ} (h : Boundary 2 1 B)
    {T : Type*} (u : T → I → ℤ) {q : ℤ} (hq : q ≠ 0)
    (hu : ∀ t, q • u t ∈ LinearMap.range B.mulVecLin)
    (hd : ∀ x y, u x - u y ∈ LinearMap.range B.mulVecLin → x = y) :
    Nat.card T < 2 ^ Fintype.card I := by
  classical
  obtain ⟨n,s,c,g,d,hn,mx⟩ := maximal (by decide : 1 < 2) B h
  have hn' : 0 < n := by
    by_contra! hle
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨a, _, _⟩ := h
    obtain ⟨j, _⟩ := Option.isSome_iff_exists.mp (g.resolve_left (by decide) (a i 0))
    exact Nat.not_lt_of_ge hle (Nat.zero_lt_of_lt j.isLt)
  let M := minor B s c
  let Q := (Fin n → ℤ) ⧸ LinearMap.range M.mulVecLin
  let r : T → Q := fun t => Submodule.Quotient.mk (selectRows s *ᵥ u t)
  have hi : Function.Injective r := by
    intro x y he
    apply hd x y
    apply detect_torsion g d mx hq
    · rw [smul_sub]
      exact (LinearMap.range B.mulVecLin).sub_mem (hu x) (hu y)
    rw [mulVec_sub]
    exact (Submodule.Quotient.eq _).mp he
  let : Finite Q := Nat.finite_of_card_ne_zero (by rw [card_det d]; exact Int.natAbs_ne_zero.mpr d)
  have hl := Nat.card_le_card_of_injective r hi
  change Nat.card T ≤ Nat.card ((Fin n → ℤ) ⧸ LinearMap.range (minor B s c).mulVecLin) at hl
  rw [card_det d] at hl
  have hb := compressed_bound hn' (by decide : 1 ≤ 2) B h s c g
  have hh : (minor B s c).det.natAbs < 2 ^ n := by
    rw [Nat.cast_one, one_pow, Nat.cast_ofNat] at hb
    have hu : |(minor B s c).det| < (2:ℤ)^n := by omega
    apply (Nat.cast_lt (α := ℤ)).mp
    rw [Int.natCast_natAbs]
    exact_mod_cast hu
  exact lt_of_le_of_lt hl (hh.trans_le (Nat.pow_le_pow_right (by decide) hn))

end JSJLocal
