module

public import Proofs.Powers
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical Function Finset

variable {P : Type} {n k : ℕ}

def evaluate (u : P → Torus) : (P →₀ ℤ) →+ Torus :=
  Finsupp.liftAddHom fun t => zmultiplesHom Torus (u t)

/-- No nonzero combination of the atoms can lie in the rotation group L. -/
def IndependentMod (L : AddSubgroup Torus) (u : P → Torus) :=
  ∀ c, evaluate u c ∈ L → c = 0

def sign (b : Bool) : ℤ := if b then 1 else -1

def coefficients (q : ℕ) (w : P → ℕ) (x : Fin n → P) (e : Fin n → Bool) : P →₀ ℤ :=
  ∑ i, Finsupp.single (x i) ((q : ℤ) * w (x i) * sign (e i))

def frequency (u : P → Torus) (w : P → ℕ) (x : Fin n → P) (e : Fin n → Bool) : Torus :=
  ∑ i, sign (e i) • (w (x i) • u (x i))

lemma evaluate_coeff (u : P → Torus) (q : ℕ) (w : P → ℕ) (x : Fin n → P) (e : Fin n → Bool) :
    evaluate u (coefficients q w x e) = q • frequency u w x e := by
  rw [coefficients, frequency, map_sum, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [evaluate, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, mul_assoc,
    mul_comm (w (x i) : ℤ), mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]

lemma coefficient_at (q : ℕ) (w : P → ℕ) (x : Fin n → P) (e : Fin n → Bool)
    (hx : Injective x) (i : Fin n) :
    coefficients q w x e (x i) = (q : ℤ) * w (x i) * sign (e i) := by
  rw [coefficients, Finsupp.finsetSum_apply, Finset.sum_eq_single i, Finsupp.single_eq_same]
  · intro j _ hj
    exact Finsupp.single_eq_of_ne (fun h => hj (hx h.symm))
  · simp

lemma coefficient_missing (q : ℕ) (w : P → ℕ) (x : Fin n → P) (e : Fin n → Bool)
    (a : P) (h : ∀ i, x i ≠ a) : coefficients q w x e a = 0 := by
  rw [coefficients, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (h i).symm

lemma sign_abs (b) : (sign b).natAbs = 1 := by cases b <;> rfl

lemma matched {q r : ℕ} (hq : 0 < q)
    {w : P → ℕ} (hw : ∀ t, 0 < w t)
    {x : Fin n → P} {e : Fin n → Bool} {y : Fin k → P} {f : Fin k → Bool}
    (hx : Injective x) (hy : Injective y)
    (he : coefficients q w x e = coefficients r w y f) (i : Fin n) :
    ∃ j, x i = y j ∧ e i = f j ∧ q = r := by
  have ha := congrArg (fun c : P →₀ ℤ => c (x i)) he
  rw [coefficient_at q w x e hx] at ha
  have hb : ∃ j, y j = x i := by
    by_contra! h
    rw [coefficient_missing r w y f _ h] at ha
    have hab := congrArg Int.natAbs ha
    simp only [Int.natAbs_mul, Int.natAbs_natCast, sign_abs, mul_one, Int.natAbs_zero] at hab
    exact (Nat.mul_pos hq (hw _)).ne' hab
  obtain ⟨j, hj⟩ := hb
  rw [← hj, coefficient_at r w y f hy] at ha
  have hab := congrArg Int.natAbs ha
  simp only [Int.natAbs_mul, Int.natAbs_natCast, sign_abs, mul_one] at hab
  have heq : q = r := Nat.eq_of_mul_eq_mul_right (hw _) hab
  subst r
  have hn : (q : ℤ) * w (y j) ≠ 0 := by exact_mod_cast (Nat.mul_pos hq (hw (y j))).ne'
  have hs := mul_left_cancel₀ hn ha
  refine ⟨j, hj.symm, ?_, rfl⟩
  cases h : e i <;> cases h' : f j <;> simp [h, h', sign] at hs ⊢

theorem signed_proof {L : AddSubgroup Torus} {u : P → Torus} (hi : IndependentMod L u)
    {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {w : P → ℕ} (hw : ∀ t, 0 < w t)
    {x : Fin (n+1) → P} {e : Fin (n+1) → Bool} {y : Fin (k+1) → P} {f : Fin (k+1) → Bool}
    (hx : Injective x) (hy : Injective y)
    (he : q • frequency u w x e - r • frequency u w y f ∈ L) :
    q = r ∧ ∃ σ : Fin (n+1) ≃ Fin (k+1), ∀ i, x i = y (σ i) ∧ e i = f (σ i) := by
  have hc : coefficients q w x e = coefficients r w y f := by
    apply sub_eq_zero.mp
    apply hi
    rw [map_sub, evaluate_coeff, evaluate_coeff]
    exact he
  choose a ha using matched hq hw hx hy hc
  choose b hb using matched hr hw hy hx hc.symm
  have h₁ : LeftInverse b a := fun i => hx ((hb (a i)).1.symm.trans (ha i).1.symm)
  have h₂ : RightInverse b a := fun j => hy ((ha (b j)).1.symm.trans (hb j).1.symm)
  exact ⟨(ha 0).2.2, ⟨a, b, h₁, h₂⟩, fun i => ⟨(ha i).1, (ha i).2.1⟩⟩

end SpectralMultiplicity
