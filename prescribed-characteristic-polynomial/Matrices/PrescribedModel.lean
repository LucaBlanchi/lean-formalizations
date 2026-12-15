module

public import Matrices.PrescribedLayers
public import Matrices.Region
public import Matrices.FlagDegrees
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Counting functions and Jordan columns for the prescribed polynomial problem. -/
namespace Matrices
open Polynomial Module LinearMap Finset
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem primaryColumn_sum (A : Module.End K V) {p : K[X]} (hm : p.Monic)
    (hi : Irreducible p) (e : ℕ) :
    p.natDegree * ∑ j ∈ Finset.range e, primaryColumn A p j =
      finrank K (ker (aeval A (p^e))) := by
  induction e with
  | zero => rw [pow_zero,map_one,show (1 : Module.End K V) = LinearMap.id from rfl,ker_id]; simp
  | succ e ih =>
    rw [sum_range_succ,mul_add,ih,primaryColumn_rank A hm hi,map_pow,map_pow,add_comm]
    exact columnLayer_rank (aeval A p) e

theorem primaryColumn_vanish (A : Module.End K V) {p g : K[X]} {e : ℕ}
    (hc : IsCoprime p g) (h : A.charpoly = p^e*g) {j : ℕ} (hj : e ≤ j) :
    primaryColumn A p j = 0 := by
  suffices primaryColumn A p e = 0 from Nat.eq_zero_of_le_zero
    ((primaryColumn_antitone A p hj).trans_eq this)
  have he : aeval A (g*p^e) = 0 := by rw [mul_comm,← h,LinearMap.aeval_self_charpoly]
  have hz := primary_kernel_eq_range (hc.pow_left (m := e)).symm he
  rw [map_pow] at hz
  have hd := (disjoint_ker_aeval_of_isCoprime A hc).eq_bot
  rw [primaryColumn,columnLayer_eq,← hz,hd]
  simp

namespace Prescribed

variable {n r : ℕ}

/-- Distinct monic factors over ℚ, each supplied with an integral lift. -/
structure Factors (n r : ℕ) where
  p : Fin r → ℚ[X]
  e : Fin r → ℕ
  monic : ∀ i,(p i).Monic
  integral : ∀ i, ∃ f : ℤ[X], f.Monic ∧ f.map (Int.castRingHom ℚ) = p i
  irred : ∀ i,Irreducible (p i)
  coprime : Pairwise fun i j => IsCoprime (p i) (p j)
  pos : ∀ i, 0 < e i
  degree : ∑ i,(p i).natDegree * e i = n

def Factors.poly (F : Factors n r) := ∏ i,(F.p i)^(F.e i)

/-- The relative additive index of the monogenic order in the integral closure. -/
def orderIndex (p : ℚ[X]) : ℕ :=
  (Algebra.adjoin ℤ ({AdjoinRoot.root p} : Set (AdjoinRoot p))).toSubmodule.toAddSubgroup.relIndex
    (integralClosure ℤ (AdjoinRoot p)).toSubmodule.toAddSubgroup

abbrev Columns (n r : ℕ) := Fin r → Fin n → ℕ

def Factors.profile (F : Factors n r) (A : Mat n) : Columns n r :=
  fun i j => primaryColumn A.toLin' (F.p i) j.val

def count (n : ℕ) (f : ℚ[X]) (T : ℝ) :=
  (family .box T (fun A : Mat n => A.charpoly = f)).card

def typeCount (F : Factors n r) (w : Columns n r) (T : ℝ) :=
  (family .box T (fun A : Mat n => A.charpoly = F.poly ∧ F.profile A = w)).card

def centralizerDegree (F : Factors n r) (w : Columns n r) :=
  ∑ i, ∑ j,(F.p i).natDegree * (w i j)^2

def exponent (F : Factors n r) (w : Columns n r) :=
  (n^2 - centralizerDegree F w)/2

def RationalConjugate (A B : Mat n) :=
  ∃ e : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ),e.conj A.toLin' = B.toLin'

def classCount (A : Mat n) (T : ℝ) := (family .box T (RationalConjugate A)).card

def TypeBound (n : ℕ) : Prop :=
  ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ {r : ℕ} (F : Factors n r) (w : Columns n r)
    {T : ℝ}, 2 ≤ T → (typeCount F w T : ℝ) ≤
      C * T^(exponent F w) * Real.log (2*T)^b *
        ∏ i, (((orderIndex (F.p i)).divisors.card : ℝ)^b)

def UniformBound (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ f : ℤ[X], f.Monic → f.natDegree = n →
    ∀ {T : ℝ}, 2 ≤ T → (count n (f.map (Int.castRingHom ℚ)) T : ℝ) ≤
      C * T^((n:ℝ)*(n-1)/2+ε)

theorem Factors.poly_monic (F : Factors n r) : F.poly.Monic :=
  monic_prod_of_monic _ _ fun i _ => (F.monic i).pow _

theorem Factors.poly_degree (F : Factors n r) : F.poly.natDegree = n := by
  rw [poly,natDegree_prod_of_monic _ _ (fun i _ => (F.monic i).pow _)]
  simpa only [natDegree_pow,mul_comm] using F.degree

theorem Factors.remove (F : Factors n r) (i : Fin r) :
    ∃ g : ℚ[X], IsCoprime (F.p i) g ∧ F.poly = F.p i ^ F.e i * g := by
  refine ⟨∏ j ∈ univ.erase i,F.p j ^ F.e j,IsCoprime.prod_right (fun j hj =>
    (F.coprime (ne_of_mem_erase hj).symm).pow_right),?_⟩
  exact (mul_prod_erase _ (fun j => F.p j ^ F.e j) (mem_univ i)).symm

theorem Factors.size_bounds (F : Factors n r) :
    r ≤ n ∧ ∀ i,F.e i ≤ n := by
  have hp (i) : F.e i ≤ (F.p i).natDegree * F.e i :=
    Nat.le_mul_of_pos_left _ (F.irred i).natDegree_pos
  have he := F.degree
  constructor
  · have hh (i : Fin r) (_ : i ∈ univ) : 1 ≤ (F.p i).natDegree * F.e i := le_trans (F.pos i) (hp i)
    simpa [he] using sum_le_sum hh
  · intro i
    exact (hp i).trans ((single_le_sum (f := fun i => (F.p i).natDegree * F.e i)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq he)

theorem Factors.profile_sum (F : Factors n r) {A : Mat n} (ha : A.charpoly = F.poly) (i : Fin r) :
    ∑ j,F.profile A i j = F.e i := by
  obtain ⟨g,hg,h⟩ := F.remove i
  have he := (Matrix.charpoly_toLin' A).trans (ha.trans h)
  have hz := primaryColumn_sum A.toLin' (F.monic i) (F.irred i) (F.e i)
  rw [primary_kernel_finrank hg.pow_left he,natDegree_pow,mul_comm (F.e i)] at hz
  have hu := Nat.eq_of_mul_eq_mul_left (F.irred i).natDegree_pos hz
  unfold profile
  rw [Fin.sum_univ_eq_sum_range (fun j => primaryColumn A.toLin' (F.p i) j)]
  refine Eq.trans ?_ hu
  symm
  exact sum_subset (range_mono (F.size_bounds.2 i)) (fun j _ hj =>
    primaryColumn_vanish A.toLin' hg he (not_lt.mp (fun h => hj (mem_range.mpr h))))

theorem Factors.profile_formula (F : Factors n r) (A : Mat n) (i : Fin r)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (F.p i).natDegree * F.profile A i ⟨j-1,by omega⟩ =
      finrank ℚ (ker (aeval A.toLin' (F.p i ^ j))) -
        finrank ℚ (ker (aeval A.toLin' (F.p i ^ (j-1)))) := by
  unfold profile
  rw [primaryColumn_difference _ (F.monic i) (F.irred i),Nat.sub_add_cancel hj]

end Prescribed
end
end Matrices
