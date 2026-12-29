module
public import Proofs.Slice
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Ultrafilter.Basic
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]


omit [Nonempty X] in theorem cauchy {u m : X → ℝ} (h : ∀ i, |u i| ≤ m i) (f : X → ℝ) :
    (𝔼 i, u i * f i)^2 ≤ (𝔼 i, m i) * (𝔼 i, m i * f i ^ 2) := by
  have p (i) := (abs_nonneg _).trans (h i)
  have s (i) : √(m i) * (√(m i) * |f i|) = m i * |f i| := by
    rw [← mul_assoc,Real.mul_self_sqrt (p i)]
  have l : |𝔼 i, u i * f i| ≤ 𝔼 i, m i * |f i| := by
    have t (i) : |u i * f i| ≤ m i * |f i| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)
    apply abs_le.mpr
    rw [← expect_neg_distrib]
    exact ⟨expect_le_expect fun i _ => (abs_le.mp (t i)).1,
      expect_le_expect fun i _ => (abs_le.mp (t i)).2⟩
  have t := expect_mul_sq_le_sq_mul_sq univ (fun i => √(m i)) (fun i => √(m i) * |f i|)
  simp only [s,Real.sq_sqrt (p _),mul_pow,sq_abs] at t
  exact (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) l 2 :
    (𝔼 i, u i * f i)^2 ≤ (𝔼 i, m i * |f i|)^2).trans t

omit [Nonempty X] in theorem pair_mean {Y : Type} [Fintype Y] (f : X × Y → ℝ) :
    𝔼 p, f p = 𝔼 x, 𝔼 y, f (x,y) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,div_eq_mul_inv,← Finset.sum_mul,
    Fintype.card_prod,Nat.cast_mul,mul_inv]
  ring

abbrev Pair (J X : Type) := (J → X) × (J → X)
def put (j : J) (p : Pair J X) (x : X) : Pair J X := (update p.1 j x,p.2)
def flip (j : J) (p : Pair J X) : Pair J X := (update p.1 j (p.2 j),update p.2 j (p.1 j))
def avg (j : J) (f : Pair J X → ℝ) (p : Pair J X) := 𝔼 x, f (put j p x)

theorem reavg (j : J) (f : Pair J X → ℝ) : 𝔼 p, f p = 𝔼 p, avg j f p := by
  let a (q : Pair J X × X) := (put j q.1 q.2,q.1.1 j)
  have h : Involutive a := by
    rintro ⟨⟨x,y⟩,z⟩
    simp [a,put]
  have e := Fintype.expect_equiv h.toPerm (fun q => f q.1) (fun q => f (put j q.1 q.2))
    (fun q => congrArg (fun r => f r.1) (h q).symm)
  rw [pair_mean,pair_mean (fun q : Pair J X × X => f (put j q.1 q.2))] at e
  simpa [avg] using e

def Skip (j : J) (f : Pair J X → ℝ) := ∀ p x, f (put j p x) = f p

theorem pull {j : J} {g : Pair J X → ℝ} (s : Skip j g) (f : Pair J X → ℝ) :
    𝔼 p, g p * f p = 𝔼 p, g p * avg j f p := by
  rw [reavg j]
  simp only [avg,s _ _,mul_expect]

theorem doubled {j : J} {u m v : Pair J X → ℝ} (s : Skip j u) (b : Skip j m)
    (h : ∀ p, |u p| ≤ m p) (e : ∀ p, m (flip j p) = m p)
    (w : ∀ p x, v (flip j (put j p x)) = v (flip j p))
    (t : ∀ p, avg j v (flip j p) = avg j v p) :
    (𝔼 p, u p * v p)^2 ≤ (𝔼 p, m p) * (𝔼 p, m p * (v p * v (flip j p))) := by
  have d : Involutive (flip (X:=X) j) := by rintro ⟨x,y⟩; simp [flip]
  have r : Skip j (fun p => m p * avg j v p) := by
    intro p x
    simp only [b p x]; simp [avg,put,update_idem]
  have k : Skip j (fun p => m p * v (flip j p)) := by
    intro p x
    simp only [b p x]
    rw [w]
  rw [pull s]
  have z := cauchy h (avg j v)
  have eq : 𝔼 p, m p * (v p * v (flip j p)) = 𝔼 p, m p * (avg j v p)^2 := by
    simp_rw [mul_comm (v _) (v (flip _ _)),← mul_assoc]
    rw [pull k]
    calc
      _ = 𝔼 p, (m p * avg j v p) * v p := Fintype.expect_equiv d.toPerm _ _
        (fun p => by change _ = (m (flip j p) * avg j v (flip j p)) * v (flip j p)
                     rw [e,t]; ring)
      _ = _ := by rw [pull r]; simp only [sq,mul_assoc]
  rwa [eq]
end SimplexRemoval.Box
