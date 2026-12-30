module

public import Proofs.Geo.ShuffleTest

/-! Bounding the cost of the divided shuffle power. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


variable {G L K : Type}

def pairings : ℕ → ℕ
  | 0 => 1
  | k+1 => pairings k * (2*k+1)

lemma pairings_pos (k : ℕ) : 0 < pairings k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [pairings];positivity

lemma divided_fee (ω : Fee) (B : Batch (G × G)) (k : ℕ) :
    (divided B k).fee ω ≤ pairings k * (B.fee ω)^k := by
  induction k with
  | zero => simp [divided,pairings]
  | succ k ih =>
    rw [divided,pairings,pow_succ]
    have t : 0 ≤ B.fee ω := B.nn _
    have h := (divided B k).fee_bind ω (first B) (divided_degree B k)
      (t:=B.fee ω * ((2:ℝ)*k+1)) (fun w e => by
        have b := first_fee B ω w
        rw [e,Nat.cast_mul,Nat.cast_ofNat] at b
        exact b)
    refine h.trans ((mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_)
    push_cast
    exact le_of_eq (by ring)

lemma cycle_fee (ω : Fee) (B : Batch (G × G)) (g : G) (k : ℕ) :
    (cycleBatch B g k).fee ω ≤ pairings (k+1) * (B.fee ω)^k := by
  have t := (divided B k).fee_bind ω (pieces g) (divided_degree B k)
    (t:=(2:ℝ)*k+1) (fun w e => by
      have b := pieces_fee g ω w
      rw [e,Nat.cast_mul,Nat.cast_ofNat] at b
      exact b)
  refine t.trans ((mul_le_mul_of_nonneg_right (divided_fee ω B k) (by positivity)).trans ?_)
  rw [pairings]
  push_cast
  exact le_of_eq (by ring)

def supportFee (A : Type) [CommRing A] : Fee where
  val x := if (x:A) = 0 then 0 else 1
  pos _ := by split <;> simp
  small _ := by split <;> simp
  sub x y := by
    rw [Int.cast_mul]
    by_cases h : (x:A) = 0
    · simp [h]
    by_cases t : (y:A) = 0
    · simp [t]
    simp only [ite_eq_right h,ite_eq_right t]
    split <;> simp

def normFee (p : ℕ) [Fact p.Prime] : Fee where
  val x := ‖(x:ℤ_[p])‖
  pos _ := norm_nonneg _
  small _ := PadicInt.norm_le_one _
  sub x y := le_of_eq (by rw [Int.cast_mul,norm_mul])

lemma Fee.power (ω : Fee) (k : ℕ) (x : ℤ) : ω.val (x^k) ≤ (ω.val x)^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero];exact ω.small 1
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (ω.sub _ _).trans (mul_le_mul_of_nonneg_right ih (ω.pos _))

end CyclicBar.Geo
